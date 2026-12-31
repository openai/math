module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Iris

/-!
# The single-level patch: equations for the lattice

Fix patch factors P and Q with injectivity and image bounds.
The modified lattice consists of ambient elements x for which:

* x lies in `w(d + r)` (pay the fee r);
* there exists y in the d-cap, with P x = ↑ Q y in the (d+r)-cap.

This file: elementary calculus with this equation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function DC Local

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {e : ℝ →+o D} {a b : ℝ}
  {r s d t : D}

/-- Cap of a lattice cochain. -/
def rawCap (F : Fabric R D) (e : ℝ →+o D) (d : D) :=
  (F.slotCap [e] ∅ d).comp (F.rf ∅ d)

theorem rawCap_up (F : Fabric R D) (e : ℝ →+o D) (k : d ≤ t) (x : (F.w d).space) :
    (F.capUp [e] ∅ k).f ((F.rawCap e d).f x) =
      (F.rawCap e t).f ⟨x, F.mono k x.2⟩ :=
  (slotCap_up_step ..).symm

theorem lace_rawCap (i : d ≤ t) (h : F.NearPin e ∅ (t - d)) :
    Lace (DC.Sub.inclusion (F.mono i)) (F.capUp [e] ∅ i) (F.rawCap e d) (F.rawCap e t) :=
  (Lace.of_bij
    (show Injective (DC.Sub.inclusion (F.mono i)).f from
      fun _ _ eq => Subtype.ext (congrArg (fun x : (F.w t).space => x.val) eq))
    (F.rf_empty_bij d) (F.rf_empty_bij t)
    (fun x => (F.up_rf ∅ i x).symm)).trans (h.lace i)

/-- Pattern for patching the fabric. -/
structure PatchPattern (F : Fabric R D) (e : ℝ →+o D) (b : ℝ) where
  P : Taut F F e
  Q : Taut F F e
  p : P.Lever b
  q : Q.Lever b

namespace PatchPattern

variable (l : F.PatchPattern e b)

theorem up (l : F.PatchPattern e b) (d : D) : d ≤ d + e b :=
  le_add_of_nonneg_right (map_nonneg e l.p.nonneg)

abbrev lhs (t : D) := (l.P.cap ∅ t).comp (F.rawCap e t)

abbrev rhs (d : D) := (F.capUp [e] ∅ (l.up d)).comp (l.Q.cap ∅ d)

structure Fits (x : F.A) (y : F.cap [e] ∅ d) : Prop where
  mem : x ∈ (F.w (d + e b)).space
  eqn : (l.lhs _).f ⟨x, mem⟩ = (l.rhs _).f y

namespace Fits

variable {l} {x x' : F.A} {y y' : F.cap [e] ∅ d}

theorem unique (h : l.Fits x y) (k : l.Fits x y') : y = y' :=
  l.q.inj d ((F.radReg_empty e).capUp_injective d l.p.nonneg (h.eqn.symm.trans k.eqn))

theorem zero : l.Fits (d := d) 0 0 where
  mem := zero_mem _
  eqn := (map_zero (l.lhs _).f).trans (map_zero _).symm

theorem add (h : l.Fits x y) (k : l.Fits x' y') : l.Fits (x + x') (y + y') where
  mem := add_mem h.mem k.mem
  eqn := (map_add (l.lhs _).f ⟨x, h.mem⟩ ⟨x', k.mem⟩).trans (by rw [h.eqn, k.eqn, map_add])

theorem smul (h : l.Fits x y) (r : R) : l.Fits (r • x) (r • y) where
  mem := Submodule.smul_mem _ _ h.mem
  eqn := (map_smul (l.lhs _).f r ⟨x, h.mem⟩).trans (by rw [h.eqn, map_smul])

theorem d_apply (h : l.Fits x y) : l.Fits (F.A.d x) ((F.cap _ _ _).d y) where
  mem := (F.w _).d_mem h.mem
  eqn := ((l.lhs _).d_f ⟨x, h.mem⟩).symm.trans (by rw [h.eqn, Hom.d_f])

theorem p_apply (h : l.Fits x y) (i : ℤ) : l.Fits (F.A.p i x) ((F.cap _ _ _).p i y) where
  mem := (F.w _).p_mem _ h.mem
  eqn := ((l.lhs _).p_f i ⟨x, h.mem⟩).symm.trans (by rw [h.eqn, Hom.p_f])

end Fits

theorem lhs_up (k : d ≤ t) (x : (F.w d).space) :
    (F.capUp [e] ∅ k).f ((l.lhs d).f x) =
      (l.lhs t).f ⟨x, F.mono k x.2⟩ := by
  simp [lhs, l.P.cap_up, F.rawCap_up]

theorem Fits.inc {l} {x : F.A} {y : F.cap [e] ∅ d} (h : Fits (b := b) l x y)
    (i : d ≤ t) : l.Fits x ((F.capUp _ _ i).f y) where
  mem := F.mono (add_le_add_left i _) h.mem
  eqn := (l.lhs_up (add_le_add_left i _) ⟨x, h.mem⟩).symm.trans (by
    rw [h.eqn]; simp [rhs, ← l.Q.cap_up, capUp_up])

theorem descend (k : d + e b ≤ t)
    (near : F.NearPin e ∅ (t - (d + e b)))
    (x : (F.w t).space) (y : F.cap [e] ∅ d)
    (eqn : (l.lhs t).f x =
      (F.capUp [e] ∅ ((l.up d).trans k)).f ((l.Q.cap ∅ d).f y)) :
    l.Fits x y := by
  obtain ⟨u, hu⟩ := l.p.cover d ((l.Q.cap ∅ d).f y)
  have eq : (F.rawCap e t).f x = (F.capUp [e] ∅ k).f u := by
    apply l.p.inj
    rw [← l.P.cap_up, hu, capUp_up]
    exact eqn
  obtain ⟨x, rfl, hx⟩ := (lace_rawCap k near).pull eq
  refine ⟨x.2, ?_⟩
  change (l.P.cap ∅ _).f ((F.rawCap e _).f x) = _
  rw [hx]
  exact hu

theorem tail (x : (F.w d).space) : ∃ y : F.cap [e] ∅ (d + e b), l.Fits x y := by
  obtain ⟨y, hy⟩ := l.q.cover d ((l.lhs d).f x)
  refine ⟨y, F.mono ((l.up d).trans (l.up _)) x.2,
    (l.lhs_up ((l.up d).trans (l.up _)) x).symm.trans ?_⟩
  conv_rhs => rw [rhs, Hom.comp_f, LinearMap.comp_apply, hy, capUp_up]

theorem pull (ha : 0 ≤ a) {x : F.A} {y : F.cap [e] ∅ (d - e a)}
    (h : l.Fits x ((F.capUp _ _ (sub_le_self d (map_nonneg e ha))).f y)) :
    l.Fits x y := by
  refine l.descend (add_le_add_left (sub_le_self _ (map_nonneg e ha)) _) ?_ ⟨x, h.mem⟩ y ?_
  · rw [add_sub_add_right_eq_sub, sub_sub_cancel]
    exact (F.radReg_empty e).nearPin ha
  · rw [h.eqn, rhs, Hom.comp_f, LinearMap.comp_apply, ← l.Q.cap_up, capUp_up]

theorem fill (ha : 0 ≤ a) (y : F.cap [e] ∅ d) :
    ∃ x : F.A, ∃ z, l.Fits x
      (y + (F.capUp _ _ (sub_le_self d (map_nonneg e ha))).f z) := by
  obtain ⟨u, hu⟩ := l.p.cover d ((l.Q.cap ∅ d).f y)
  let s := d - e a
  let j : s ≤ d := sub_le_self d (map_nonneg e ha)
  let t := s - e b
  let i : t ≤ s := sub_le_self s (map_nonneg e l.p.nonneg)
  let k := (i.trans j).trans (l.up d)
  have near : F.NearPin e ∅ (d + e b - t) := by
    have ht : d + e b - t = e (b + a + b) := by simp [t, s]; abel
    rw [ht]
    exact (F.radReg_empty e).nearPin (add_nonneg (add_nonneg l.p.nonneg ha) l.p.nonneg)
  obtain ⟨x, v, hx⟩ := (lace_rawCap k near).fill u
  obtain ⟨z, hz⟩ := l.q.lift (sub_add_cancel ..).le i ((l.P.cap ∅ t).f v)
  refine ⟨x, z, x.2, ?_⟩
  change (l.P.cap ∅ _).f ((F.rawCap e _).f x) = _
  rw [sub_eq_iff_eq_add.mp hx, map_add, hu, ← l.P.cap_up,
    map_add (l.rhs d).f]
  change _ = _ + (F.capUp _ _ (l.up d)).f ((l.Q.cap ∅ d).f ((F.capUp _ _ j).f z))
  rw [← l.Q.cap_up, hz, capUp_up, capUp_up]
  rfl

/-- The modified lattice. -/
abbrev new : Fabric R D where
  A := F.A
  w d := {
    space := {
      carrier := {x | ∃ y : F.cap [e] ∅ d, l.Fits x y}
      zero_mem' := ⟨_, Fits.zero⟩
      add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, k⟩; exact ⟨_, h.add k⟩
      smul_mem' := by rintro r _ ⟨_, h⟩; exact ⟨_, h.smul r⟩
    }
    d_mem := by rintro _ ⟨_, h⟩; exact ⟨_, h.d_apply⟩
    p_mem := by rintro i _ ⟨_, h⟩; exact ⟨_, h.p_apply i⟩
  }
  mono := by rintro _ _ i _ ⟨_, h⟩; exact ⟨_, h.inc i⟩

@[no_expose] def grab (d : D) (x : (l.new.w d).space) : F.cap [e] ∅ d :=
  Classical.choose x.2

theorem grabbed (d : D) (x : (l.new.w d).space) : l.Fits x (l.grab d x) :=
  Classical.choose_spec x.2

def line : IrisLine l.new F e where
  f d := {
    f := {
      toFun := l.grab d
      map_add' := fun x y => (l.grabbed d (x + y)).unique ((l.grabbed d x).add (l.grabbed d y))
      map_smul' := fun r x => (l.grabbed d (r • x)).unique ((l.grabbed d x).smul r)
    }
    d_f := fun x => (l.grabbed d x).d_apply.unique (l.grabbed d ((l.new.w d).cx.d x))
    p_f := fun i x => ((l.grabbed d x).p_apply i).unique (l.grabbed d ((l.new.w d).cx.p i x))
  }
  up h x := ((l.grabbed _ x).inc h).unique (l.grabbed _ ⟨x, l.new.mono h x.2⟩)

theorem inter : ∃ g : Taut F l.new e,
    g.comp l.line.taut = Taut.id _ _ ∧ l.line.taut.comp g = Taut.id _ _ := by
  apply Taut.exists_inverse
  intro a ha d
  apply IrisLine.bijective
  · rintro x ⟨z, hz⟩
    exact ⟨z, l.pull ha (by rw [hz]; exact l.grabbed d x)⟩
  · intro y
    obtain ⟨x, z, h⟩ := l.fill ha y
    refine ⟨⟨x, _, h⟩, z, ?_⟩
    rw [eq_sub_iff_add_eq, add_comm]
    exact h.unique (l.grabbed d ⟨x, _, h⟩)

theorem peek_id : l.new.Carries F F.A.id (e b) :=
  fun d x hx => (l.grabbed d ⟨x, hx⟩).mem

theorem veil_id : F.Carries l.new F.A.id (e b) :=
  fun _ x hx => l.tail ⟨x, hx⟩

def probe : Probe F l.new e b where
  peek := l.peek_id.op ∅
  veil := l.veil_id.op ∅
  dec := l.line.taut
  enc := l.inter.choose

theorem raw (d : D) (x : (l.new.w d).space) :
    (l.probe.read ∅ d).f ((l.new.rf ∅ d).f x) = l.grab d x :=
  l.line.taut_cap d x

theorem ok : l.probe.OK where
  nonneg := l.p.nonneg
  veil_peek := by apply Op.ext_rf; intros; rfl
  peek_veil := by apply Op.ext_rf; intros; rfl
  enc_dec := l.inter.choose_spec.1
  dec_enc := l.inter.choose_spec.2

theorem licensed : l.probe.Licensed l.P l.Q := by
  refine Probe.licensed_of l.ok ?_
  intro d z
  obtain ⟨x, rfl⟩ := l.new.rf_surj _ _ z
  rw [l.raw]
  exact (l.grabbed d x).eqn

end PatchPattern

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
