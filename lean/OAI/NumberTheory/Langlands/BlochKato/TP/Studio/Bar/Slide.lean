module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Portal
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Glide
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Function DC

variable {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {t : Bar P S B} {X : Twist P S → Submodule R E}

local notation "D" => Twist P S

variable {F : Fabric R (Twist P S)} {η : E →ₗ[R] F.A} {g : t.Wind}
variable (c : t.Cast X F η) (h : t.Fueled X g)
include c h

namespace Cast

variable (r : Pair) {p q : S} (pq : t.Arms p q)
include pq

local notation "a" => stitch (P := P) r p
local notation "b" => stitch (P := P) r q
local notation "K" => ({a,b} : Set D)

lemma touch_slot : Meet F.w a b :=
  c.meets (h.toSeed.sat_stitch_meet r pq)

omit c h [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [Turn S]
  [Lattice B] [IsOrderedAddMonoid B] in
private lemma den (d : D) :
    (F.den K d).space = two (fun e => (F.w e).space) d a b := by
  rw [F.den_insert (stitch_nonneg.mpr pq.lp), F.den_singleton (stitch_nonneg.mpr pq.lq),
    DC.Sub.sup_space]
  rfl

private lemma dies_slot (i : ℕ) (hi : i ∈ r.ends) (d : D) (x : F.slot K d) :
    ∃ z : g.Pin, (F.up K (show d ≤ d + mark i z.1 from
      le_add_of_nonneg_right (mark_nonneg.mpr (g.positive z.2)))).f x = 0 := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  have := g.pins
  obtain ⟨z,k⟩ := ((c.start h).dies d r _ _ pq i hi x.1 x.2).exists
  refine ⟨z,?_⟩
  rw [F.up_rf,F.rf_zero,den r pq]
  exact k

private lemma anchor (i : ℕ) (hi : i ∈ r.ends) {m : P} (hm : 0 ≤ m)
    (fresh : ∀ z, g.pin z → z ⊓ m = 0) (d : D) :
    (F.up K (show d ≤ d + mark i m from
      le_add_of_nonneg_right (mark_nonneg.mpr hm))).Quasi := by
  apply Hom.quasi_of_bijective
  have reg : F.Reg K := Fabric.reg_pair (stitch_nonneg.mpr pq.lp)
    (stitch_nonneg.mpr pq.lq) (c.touch_slot h r pq)
  have fin : (K).Finite := by simp
  have sq (z : g.Pin) :=
    ((c.covered h) i (fresh z.1 z.2)).symm.square fin reg d
  constructor
  · intro x y eq
    obtain ⟨z,k⟩ := dies_slot c h r pq i hi _ (x - y)
    rw [map_sub,sub_eq_zero] at k
    exact (sq z).ext eq k
  · intro x
    obtain ⟨z,k⟩ := dies_slot c h r pq i hi _ x
    obtain ⟨y,e,_⟩ := (sq z).glue (k.trans (map_zero _).symm)
    exact ⟨y,e⟩

/-- Slide to an older twist at matching width. Any class first comes from an
older twist by divisibility; then shift its width back up using anchor isomorphisms. -/
lemma slide (d : D) (i : ℤ)
    (back : ∀ e, t.Older d r e → t.bed.shift e = t.bed.shift d → (F.slot K e).Van i) :
    (F.slot K d).Van i := by
  have zero (x : (F.slot K d).H i) : x = 0 := by
    obtain ⟨x,_,dx,rfl⟩ := (F.slot K d).exists_cls x
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [Hom.d_f,F.rf_zero,den r pq] at dx
    obtain ⟨u,hu,un,y,hy,dy,xy⟩ := (c.start h).divisible F.A.d
      (fun e => (F.w e).d_mem) r pq d x.2 dx (d.2 r)
    let e := d - stitch r u
    let z := (F.rf K e).f ⟨y,hy⟩
    have dz : (F.slot K e).d z = 0 := by
      unfold z
      rw [Hom.d_f,F.rf_zero,den r pq]; exact dy
    have le : e ≤ d := sub_le_self _ (stitch_nonneg.mpr hu)
    have eq : (F.rf K d).f x = (F.up K le).f z := by
      unfold z
      rw [F.up_rf, ← sub_eq_zero, ← map_sub, F.rf_zero,den r pq]
      exact xy
    suffices van : (F.slot K e).Van i by
      rw [eq,← Hom.H_cls _ _ dz,Subsingleton.elim ((F.slot K e).cls i z) 0,map_zero]
    obtain ⟨m,hm,mass,fresh⟩ := g.anchor (t.bed.mass u) (by simpa using h.ok.bed.mass_mono hu)
    obtain ⟨n,hn,cost,spare⟩ := g.anchor (t.bed.mass (turn u))
      (by simpa using h.ok.bed.mass_mono (turn_nonneg.mpr hu))
    rw [(anchor c h r pq r.i (by simp) hm fresh e).van_iff,
      (anchor c h r pq r.j (by simp) hn spare _).van_iff]
    have old : t.Older d r e := older_sub un
    refine back _ (old.congr (by simp)) ?_
    simp [e, mass,cost,add_assoc]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end Cast
end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
