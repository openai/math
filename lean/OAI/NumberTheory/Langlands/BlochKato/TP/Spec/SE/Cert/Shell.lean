module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Close
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Cert.Clip

/-!
# From shell and tail gains to certificate equations

For short relations, first clip drivers and discard the passenger shell, but
keep both the clipped passenger and far passenger. Up to negligible order this
hasn't changed the relation. Then project the resulting expression onto a slightly
wider passenger cube. Multipliers of any passenger are so narrow that this keeps
the clipped passenger and kills the far passenger, exactly giving the relation
at clipped atoms.

Safe exact equations are more direct, via relative error propagation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal

namespace Cert

variable {ι T : Type} [Fintype ι] {B : T → Band ι} {wide : Set T}
    {K C L N : ℕ} {δ : ℝ} {A Atom : Type} [Ring A]
    (c : Cert B wide K C L N δ A Atom)

variable {X Y : Sky ι} {s : ℝ≥0} {p : Dial}
    {u : Option ι → X.R} {G : Extras Atom wide → X.R}

abbrev mask (X : Sky ι) (p : Dial) (b : ℝ) :=
  X.select home (normal p.e) (fun _ => b)

def gap (X : Sky ι) (p : Dial) (x : X.R) :=
  mask X p (p.P+2*p.g) x - mask X p p.P x

structure Clean (X : Sky ι) (s : ℝ≥0) (p : Dial) (G : Extras Atom wide → X.R) : Prop where
  drivers (i) : c.passenger i = false →
    X.Tick s (p.a-p.d) (G (.inl i) - c.clip p G (.inl i))
  passengers (i) : c.passenger i = true →
    X.Tick s (p.a-p.d) (gap X p (G (.inl i)))
  special (t) : X.Tick s (p.β L-p.d) (G (.inr t) - c.clip p G (.inr t))

def middle (p : Dial) (G : Extras Atom wide → X.R) (i : Extras Atom wide) : X.R :=
  if pass c.passenger i then G i - gap X p (G i) else c.clip p G i

namespace Active

variable {c} (r : c.Active X s p u G)

private theorem carry (h : p.Tuned B wide K C L N δ) (i : Atom) (hi : c.passenger i = true) :
    mask X p (p.P+2*p.g) (c.middle p G (.inl i)) = c.clip p G (.inl i) ∧
    ∀ j, X.Edge home (normal p.e j) p.P (c.clip p G (.inl i)) := by
  have he : c.target p (.inl i) = fun _ => p.P := by simp [target,cube,hi]
  have edge j := c.clip_edge p G (.inl i) j
  simp only [he] at edge
  refine ⟨?_, edge⟩
  have eq : c.clip p G (.inl i) = mask X p p.P (G (.inl i)) := by rw [clip, he]
  have outer := X.select_nested home (normal p.e)
    (r := fun _ => p.P+2*p.g) le_rfl (G (.inl i))
  have pass' : pass (wide := wide) c.passenger (.inl i) = true := hi
  rw [middle, ite_eq_left pass', gap, ← eq, map_sub, map_sub, outer,
    sub_sub_cancel]
  exact Sky.select_fixed (fun j => (edge j).mono (by linarith [h.g]))

private theorem carry_mul (h : p.Tuned B wide K C L N δ)
    {z : X.R} (hz : ∀ j, X.Edge home (normal p.e j) p.g z)
    (i : Atom) (hi : c.passenger i = true) :
    mask X p (p.P+p.g) (z * c.middle p G (.inl i)) = z * c.clip p G (.inl i) := by
  obtain ⟨eq,bound⟩ := carry (G := G) h i hi
  rw [mask, Sky.select_mul (s := fun _ => p.P+2*p.g)]
  · unfold mask at eq
    rw [eq]
    exact Sky.select_fixed fun j => ((hz j).mul (bound j)).mono (by linarith)
  · intro j
    rw [← normal_flip]
    exact (hz _).mono (by linarith)

include r

private theorem piece {w : Exp ι} (hw : ∀ j, w j ≤ L)
    (l : List (Extras Atom wide)) (hl : l.length ≤ L)
    (hleft : ∀ i ∈ l, i.isLeft) (hp : l.countP (pass c.passenger) ≤ 1) :
    mask X p (p.P+p.g) (hop u w * (l.map (c.middle p G)).prod) =
      hop u w * (l.map (c.clip p G)).prod := by
  have hw' : ∀ j, (w j : ℝ) ≤ L := by exact_mod_cast hw
  have aux (d : List (Extras Atom wide)) (hd : d.length ≤ L)
      (hleft' : ∀ i ∈ d, i.isLeft) (hn : ∀ i ∈ d, ¬pass c.passenger i = true) :
      d.map (c.middle p G) = d.map (c.clip p G) ∧
      ∀ j, X.Edge home (normal p.e j) p.g (hop u w * (d.map (c.clip p G)).prod) := by
    refine ⟨List.map_congr_left (fun i hi => ite_eq_right (hn i hi)), fun j => ?_⟩
    refine ((r.plant.bound_short r.tune.tol_le hw' j).mul
      (Gauge.Cap.list_le r.tune.D.le hd ?_)).edge (by rw [nsmul_eq_mul]; exact r.tune.drift)
    rintro (i|t) hm
    · refine (c.clip_edge p G (.inl i) j).bound.mono ?_
      have hne : ¬c.passenger i = true := hn _ hm
      simp [target,cube,hne]
    · cases hleft' _ hm
  by_cases hn : ∀ i ∈ l, ¬pass c.passenger i = true
  · obtain ⟨eq,hz⟩ := aux l hl hleft hn
    rw [eq]
    exact Sky.select_fixed (fun j => (hz j).mono (by linarith [r.tune.P]))
  push Not at hn
  obtain ⟨i,hm,hi⟩ := hn
  obtain ⟨d,d',rfl⟩ := List.append_of_mem hm
  obtain ⟨eq,hz⟩ := aux (d++d') (by simp at hl ⊢; omega)
    (fun k hk => hleft k (by simp at hk ⊢; tauto)) (List.countP_eq_zero.mp (by
      rw [List.countP_append, List.countP_cons, ite_eq_left hi] at hp
      rw [List.countP_append]; omega))
  have f (v : Extras Atom wide → X.R) :
      hop u w * ((d ++ i :: d').map v).prod =
        (hop u w * ((d++d').map v).prod) * v i := by
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    ring
  rw [f, f (c.clip p G), eq]
  cases i with
  | inl i => exact carry_mul r.tune hz i hi
  | inr t => cases hi

private theorem near {q : Poly (Exp ι) (Extras Atom wide)} (hq : c.Relation q) :
    mask X p (p.P+p.g) (sub u (c.middle p G) q) =
      sub u (c.clip p G) q := by
  rw [sub_sum, sub_sum, map_sum]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  obtain ⟨hw,hl,hp,hleft⟩ := hq.bound x hx
  rw [map_zsmul, piece r hw _ hl hleft hp]

private theorem pair_middle (clean : c.Clean X s p G) (i : Atom) :
    ((X.time s).pair p.d).Cap p.a (G (.inl i), c.middle p G (.inl i)) := by
  have tick := r.ordinary i
  have gap : X.Tick s (p.a-p.d) (G (.inl i) - c.middle p G (.inl i)) := by
    rw [middle]
    split
    · rename_i h
      rw [sub_sub_cancel]
      exact clean.passengers i h
    · rename_i h
      exact clean.drivers i (Bool.eq_false_iff.mpr h)
  have h := tick.sub (gap.mono (by linarith [r.tune.d]))
  rw [sub_sub_cancel] at h
  exact ⟨tick,h,gap⟩

theorem relation (clean : c.Clean X s p G) {q} (hq : c.Relation q) :
    X.Tick s (p.β L - p.d) (sub u (c.clip p G) q) := by
  rw [← near r hq]
  exact (hq.compare r.genuine r.plant.tick_hop r.tune.a.le (pair_middle r clean)).screen ..

theorem works (clean : c.Clean X s p G)
    {M : ℝ} (hm : (M+1)*p.β L ≤ p.d)
    {q : Word T} (hq : c.Works q) :
    X.Tick s ((q.weight - M)*p.β L)
      (Word.numer (common u K N) (c.writeLetter p u G) q) := by
  rw [writeLetter, ← sub_numerator]
  rcases hq with hc | ⟨hq,hs⟩
  · refine (cap_certified hc r.plant.tick_hop (fun _ => relation r clean)).mono ?_
    have : 0 ≤ q.weight * p.β L := mul_nonneg (by positivity) r.tune.β_pos.le
    linarith
  · have d (i) (hi : c.passenger i = false) :
        ((X.time s).pair p.d).Cap p.a (G (.inl i), c.clip p G (.inl i)) :=
      ⟨r.ordinary i, (r.ordinary i).screen .., clean.drivers i hi⟩
    have w (t) : ((X.time s).pair p.d).Cap (p.β L) (G (.inr t), c.clip p G (.inr t)) :=
      ⟨r.special t, (r.special t).screen .., clean.special t⟩
    refine (compare_safe r.genuine hq hs r.plant.tick_hop r.tune.a.le d w).mono ?_
    change _ * p.β L - p.d ≤ _
    linarith [r.tune.β_pos]

end Active
end Cert
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
