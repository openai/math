module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q.Atom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Tide

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set Filter Topology MeasureTheory
open Cyc Common.Hodge WeilGroup

variable {p : Nat.Primes}

open Current _root_.CategoryTheory CategoryTheory SharedCat P2
open scoped SharedCat.Cut

section
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C]

lemma enters_trans {F : T ⥤ C} {i j k : T} {a : Sat F F i} {b : Sat F F j} {c : Sat F F k}
    (h : Enters a b) (g : Enters b c) : Enters a c := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨g,rfl⟩ := g
  refine ⟨(f.comp g).relax (sub_add_sub_cancel ..).le, ?_⟩
  rw [Sat.relax_comp_left, Sat.relax_comp_right, Sat.assoc]
  rfl

lemma enters_mul {F : T ⥤ C} {a b c : End F}
    (e : a = b * c) : Enters (Sat.ofNat a.coeHom) (Sat.ofNat b.coeHom) := by
  refine ⟨(Sat.ofNat c.coeHom).relax (sub_self (0:T)).ge, ?_⟩
  rw [e, End.coeHom_mul, Sat.ofNat_comp, Sat.relax_comp_left]
  rfl

end

attribute [local irreducible] QSlot

-- Shared setup of `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P3/Current/Tide.lean`.
variable {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {F : Obj M ⥤ D} [F.Additive] {b : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}
variable {L : Layer n F b X x y}

private abbrev truncation (n N : ℕ) := Ideal.Quotient.mk (Cyc.box (p:=p) n N 0)

private lemma enters_crop {N : ℕ} {a c : Bi p} {qs}
    (l : QSlot.Live X (pins p x y) qs)
    (hx : QSlot.Killed (QSlot X qs) (expPin p x N)) (s)
    (h : truncation n N c ∣ truncation n N a) :
    Enters (beam l 0 (L.crop s a)) (beam l 0 (L.crop s c)) := by
  obtain ⟨r,e⟩ := h
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [← map_mul, Ideal.Quotient.eq] at e
  have h : Cyc.box n N 0 ≤ L.relations l s := box_le.mpr
    ⟨Ideal.zero_mem _,L.p_mem _ _,L.z_mem l .fst N hx s⟩
  have m := (L.mem_relations ..).mp (h e)
  rw [map_sub, map_sub, sub_eq_zero, map_mul, map_mul] at m
  exact enters_mul m

private lemma Halo.strict {A : Chart p} {j K U} (h : Halo A j K U)
    {c c' : ℝ} (hc : 0 ≤ c) (hlt : c < c') : Strict (h.profile c) (h.profile c') := by
  intro i hi
  rw [h.inside hc (h.support hi), h.inside (hc.trans hlt.le) (h.support hi)]
  exact (div_lt_div_iff_of_pos_right h.pos).mpr hlt

variable (calm : L.Calm) (A : Chart p) (j : WeilGroup p) (k : ℤ) (w : ℕ)
    (hw : (p:ℕ)^(n-1) ∣ w) (N : ℕ)

include calm hw

/-- If a seam covers less than the atom's weight in a sufficiently fine halo
and vanishes off the halo, it divides the powered diagonal difference (on event).
K uniform in seam, event, and slot, for fixed x-duration bound. -/
theorem squeeze_upper {c : ℝ} (hc : 0 ≤ c) (hlt : c < weight A j k w) :
    ∃ K, ∀ U (h : Halo A j K U) {qs} (l : QSlot.Live X (pins p x y) qs),
      QSlot.Killed (QSlot X qs) (expPin p x N) →
      ∀ (E : Cut Seam), E.val.Compact →
      ∀ s, MeasurableSet s → (h.profile c).Covers E.val s →
      Enters (beam l 0 (L.crop s (atom A (amb p) j k w))) (beam l (seamCut x y E) 1) := by
  obtain ⟨c',lt,lt'⟩ := exists_between hlt
  have cuts := box_cuts (p:=p) n N 0
  obtain ⟨K,hK⟩ := eventually_upper A j k w ((amb p).map (truncation n N))
    cuts.zeroP cuts.zeroX hw (hc.trans lt.le) lt'
  refine ⟨K, fun U h _ l hx E hE s ms cov => ?_⟩
  obtain ⟨u,hd,he⟩ := ((hK U h).and (calm.swell l hE ms cov (h.strict hc lt)
    (h.stable_profile (hc.trans lt.le)))).exists
  refine enters_trans (enters_crop l hx s ?_) (he false)
  rw [Chart.P, Chart.map_product, atom, map_pow, Chart.map_factor]
  exact hd

/-- Conversely if the seam dominates a profile heavier than the atom on a
sufficiently fine halo, the powered diagonal difference divides it. -/
theorem squeeze_lower {c : ℝ} (hlt : weight A j k w < c) :
    ∃ K, ∀ U (h : Halo A j K U) {qs} (l : QSlot.Live X (pins p x y) qs),
      QSlot.Killed (QSlot X qs) (expPin p x N) →
      ∀ (E : Cut Seam), E.val.Compact →
      ∀ s, MeasurableSet s → Layer.Below (h.profile c) E s →
      Enters (beam l (seamCut x y E) (L.proj s)) (beam l 0 (L.bi (atom A (amb p) j k w))) := by
  obtain ⟨c',lt',lt⟩ := exists_between hlt
  have hc : 0 ≤ c' := (weight_nonneg ..).trans lt'.le
  have cuts := box_cuts (p:=p) n N 0
  obtain ⟨K,hK⟩ := eventually_lower A j k w ((amb p).map (truncation n N))
    cuts.zeroP cuts.zeroX hw lt'
  refine ⟨K, fun U h _ l hx E hE s ms belo => ?_⟩
  obtain ⟨u,hd,he⟩ := ((hK U h).and (calm.ebb l hE ms belo (h.strict hc lt)
    (h.stable_profile hc))).exists
  refine enters_trans (he false) ?_
  have e (a) : L.bi a = L.crop univ a := by rw [Layer.crop_eq, Events.univ, mul_one]
  rw [e, e (atom ..)]
  refine enters_crop l hx univ ?_
  rw [Chart.P, Chart.map_product, atom, map_pow, Chart.map_factor]
  exact hd

omit hw
variable {qs : List (Cut (Twist I (RefinedPole p) Seam))}
  (l : QSlot.Live X (pins p x y) qs)

lemma upper_zero (E : Cut Seam) (hE : E.val.Compact) (s) (ms : MeasurableSet s)
    (h : (0 : EdgeProfile p).Covers E.val s) :
    Enters (beam l 0 (L.proj s)) (beam l (seamCut x y E) 1) := by
  have st : Strict (0 : EdgeProfile p) 0 := fun i hi => (hi rfl).elim
  let B : Chart p := ⊥
  obtain ⟨u,t,he⟩ := ((B.eventually_on 0).and (calm.swell l hE ms h st
    (fun _ _ _ => rfl))).exists
  have : u.labels = 0 := Multiset.eq_zero_of_forall_notMem (fun i hi => t i hi rfl)
  specialize he false
  rwa [Chart.P, Chart.product, this, mp_zero, Layer.crop_one] at he

lemma lower_dark :
    ∃ K c, 0 ≤ c ∧
      ∀ U (h : Halo A 1 K U) (E : Cut Seam), E.val.Compact →
      ∀ s, MeasurableSet s → Layer.Below (h.profile c) E s →
      beam l (seamCut x y E) (L.proj s) = 0 := by
  obtain ⟨N,hx⟩ := Layer.killed_exponent l .fst
  obtain ⟨N',hy⟩ := Layer.killed_exponent l .snd
  obtain ⟨k,hk⟩ : ∃ k : ℤ, max (N:ℝ) N' ≤ A.beta k := by
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt ((max (N:ℝ) N') / A.wt) (p_gt p)
    exact ⟨-t, by simpa [Chart.beta, scale] using ((div_lt_iff₀' A.pos).mp ht).le⟩
  let w := (p:ℕ)^(n-1)
  obtain ⟨c,hc⟩ := exists_gt (weight A 1 k w)
  obtain ⟨K,hK⟩ := squeeze_lower calm A 1 k w dvd_rfl N hc
  refine ⟨K,c,(weight_nonneg ..).trans hc.le, fun U h E hE s ms hs => ?_⟩
  obtain ⟨f,e⟩ := hK _ h l hx E hE s ms hs
  suffices hz : atom A (amb p) 1 k w ∈ L.relations l univ by
    rw [Layer.mem_relations, Layer.crop_eq, Events.univ, mul_one] at hz
    rw [← e, beam, hz]
    simp
    have eq : Sat.ofNat (F:=QSlot X qs) (G:=QSlot X qs) 0 = 0 := by
      apply Sat.ext; intros; simp
    rw [eq, Sat.comp_zero, Sat.relax_zero]
  have leg (i : Side) (m : ℕ)
      (hi : QSlot.Killed (QSlot X qs) (expPin p (i.axis x y) m))
      (hm : m ≤ A.beta k) :
      i.leg (AInf.teich (root k A.t)) ∈ L.relations l univ := by
    have dv : pFlat p ^ m ∣ root k A.t := by
      rwa [← v_le_iff_dvd, A.v_root, Cyc.v_pow (r:=1) Cyc.v_pFlat, mul_one, WithTop.coe_le_coe]
    refine Ideal.mem_of_dvd _ ?_ (L.z_mem l i m hi univ)
    simpa only [AInf.z, map_pow] using map_dvd i.leg (map_dvd AInf.teich dv)
  rw [atom, Chart.factor, hatTilt_one]
  refine Ideal.pow_mem_of_mem _ (sub_mem (leg .snd _ hy (le_trans (le_max_right ..) hk))
    (leg .fst _ hx (le_trans (le_max_left ..) hk))) w ?_
  exact pow_pos p.2.pos _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Q
