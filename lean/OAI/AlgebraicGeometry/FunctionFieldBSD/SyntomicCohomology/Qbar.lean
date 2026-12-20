module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Package
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Probe
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.MV

/-!
# The extension at a given precision

Reduction of the lift torsor modulo `p^n N`.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

open scoped Matrix

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

variable {p : ℕ} {R k : Type} [CommRing R] [CommRing k] {π : R →+* k}
  {A : AGp (Sp k)} {U : A.UVE} {m : Model p π U}

namespace Package

open ModPower

variable (c : Package m) (X : Probe p π) (n : ℕ)

lemma locLaw : c.toQCData.LocalLaw X.s := c.law.localLaw X.good _

lemma redLaw : c.toQCData.RedLaw X.ρ X.r X.comm := c.law.redLaw X.good X.reduction X.comm

lemma mapLaw {X Y : Probe p π} (f : X.Map Y) : c.toQCData.MapLaw f.φ f.s :=
  c.law.mapLaw X.good Y.good f.φ f.s

/-- The group of point lifts modulo p^n times differences of lifts. -/
def Qbar : Type :=
  (c.Q X.s) ⧸ ((p ^ n : ℕ) • c.ins X.s).range

instance : AddCommGroup (c.Qbar X n) := by unfold Qbar; infer_instance

def qmk : c.Q X.s →+ c.Qbar X n := QuotientAddGroup.mk' _

lemma qmk_surjective : Surjective (c.qmk X n) := QuotientAddGroup.mk'_surjective _

lemma qmk_zero_iff (q : c.Q X.s) :
    c.qmk X n q = 0 ↔ ∃ x, p ^ n • c.ins X.s x = q :=
  (QuotientAddGroup.eq_zero_iff ..)

lemma pow_qmk_ins (x : m.Idx → X.T) :
    p ^ n • c.qmk X n (c.ins X.s x) = 0 := by
  rw [← map_nsmul]
  exact (c.qmk_zero_iff ..).mpr ⟨_, rfl⟩

section

variable {G : Type*} [AddCommGroup G] (f : c.Q X.s →+ G)
  (h : ∀ x, p ^ n • f (c.ins X.s x) = 0)

def qdesc : (∀ x, p ^ n • f (c.ins X.s x) = 0) → (c.Qbar X n →+ G) :=
  fun h => QuotientAddGroup.lift _ f (by
    rintro _ ⟨x, rfl⟩
    change f (p ^ n • c.ins X.s x) = 0
    rw [map_nsmul, h])

@[simp] lemma qdesc_qmk (q : c.Q X.s) : c.qdesc X n f h (c.qmk X n q) = f q := rfl

end

def insBar : (m.Idx → ModPower p X.T n) →+ c.Qbar X n :=
  vdesc p n ((c.qmk X n).comp (c.ins X.s)) (c.pow_qmk_ins X n)

@[simp] lemma insBar_vmk (x : m.Idx → X.T) :
    c.insBar X n (vmk p n x) = c.qmk X n (c.ins X.s x) := by
  rw [insBar, vdesc_vmk, AddMonoidHom.comp_apply]

lemma insBar_injective : Injective (c.insBar X n) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨x, rfl⟩ := vmk_surjective p n x
  rw [insBar_vmk, qmk_zero_iff] at hx
  obtain ⟨z,hz⟩ := hx
  exact (exact_vmk ..).mpr ⟨z, (c.locLaw X).ins_injective ((map_nsmul ..).trans hz)⟩

def pointBar : c.Qbar X n →+ A.atPt X.r :=
  c.qdesc X n (c.point _ _ X.comm) (by
    intro x
    rw [(c.redLaw X).exact.apply_apply_eq_zero, smul_zero])

@[simp] lemma pointBar_qmk (q : c.Q X.s) :
    c.pointBar X n (c.qmk X n q) = c.point _ _ X.comm q := rfl

lemma pointBar_surjective : Surjective (c.pointBar X n) := by
  intro a
  obtain ⟨q, rfl⟩ := (c.redLaw X).point_surjective a
  exact ⟨_, c.pointBar_qmk X n q⟩

@[simp] lemma pointBar_insBar (x : m.Idx → ModPower p X.T n) :
    c.pointBar X n (c.insBar X n x) = 0 := by
  obtain ⟨x, rfl⟩ := vmk_surjective p n x
  rw [insBar_vmk, pointBar_qmk]
  exact (c.redLaw X).exact.apply_apply_eq_zero x

lemma exact_pointBar : Exact (c.insBar X n) (c.pointBar X n) := by
  intro q
  constructor
  · intro h
    obtain ⟨q, rfl⟩ := c.qmk_surjective X n q
    rw [pointBar_qmk] at h
    obtain ⟨x, rfl⟩ := ((c.redLaw X).exact q).mp h
    exact ⟨_, c.insBar_vmk X n x⟩
  · rintro ⟨_, rfl⟩
    rw [pointBar_insBar]

def liftP : A.atPt X.r →+ c.Qbar X n :=
  (c.pointBar X n).liftOfSurjective (c.pointBar_surjective X n)
    ⟨nsmulAddMonoidHom (p ^ n), by
      rintro q h
      obtain ⟨x,rfl⟩ := (c.exact_pointBar X n q).mp h
      change p ^ n • c.insBar X n x = 0
      rw [← map_nsmul, vpow_nsmul, map_zero]⟩

lemma liftP_pointBar (q : c.Qbar X n) :
    c.liftP X n (c.pointBar X n q) = p ^ n • q := by
  rw [liftP, AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply]
  rfl

lemma liftP_point (q : c.Q X.s) :
    c.liftP X n (c.point _ _ X.comm q) = p ^ n • c.qmk X n q :=
  c.liftP_pointBar X n (c.qmk X n q)

lemma pointBar_liftP (a : A.atPt X.r) :
    c.pointBar X n (c.liftP X n a) = p ^ n • a := by
  obtain ⟨q,rfl⟩ := c.pointBar_surjective X n a
  rw [liftP_pointBar, map_nsmul]

section

variable {X} {Y Z : Probe p π} (f : X.Map Y)

def mapBar : c.Qbar X n →+ c.Qbar Y n :=
  c.qdesc X n ((c.qmk Y n).comp (c.map f.φ f.s)) (by
    intro x
    rw [AddMonoidHom.comp_apply, (c.mapLaw f).map_ins, pow_qmk_ins])

@[simp] lemma mapBar_qmk (q : c.Q X.s) :
    c.mapBar n f (c.qmk X n q) = c.qmk Y n (c.map f.φ f.s q) := rfl

lemma mapBar_insBar (x : m.Idx → ModPower p X.T n) :
    c.mapBar n f (c.insBar X n x) = c.insBar Y n (vmap p n f.φ x) := by
  obtain ⟨x,rfl⟩ := vmk_surjective p n x
  simp only [insBar_vmk, mapBar_qmk, vmap_vmk, (c.mapLaw f).map_ins]

lemma point_map (q : c.Q X.s) :
    c.point _ _ Y.comm (c.map f.φ f.s q) =
      A.mapPt f.ψ f.r (c.point _ _ X.comm q) := by
  simp only [QCData.point, AddMonoidHom.comp_apply]
  rw [(c.mapLaw f).red_map _ _ X.comm _ _ Y.comm _ f.r f.ρ]
  exact AGp.Hom.pt_mapPt ..

lemma pointBar_mapBar (q : c.Qbar X n) :
    c.pointBar Y n (c.mapBar n f q) =
      A.mapPt f.ψ f.r (c.pointBar X n q) := by
  obtain ⟨q,rfl⟩ := c.qmk_surjective X n q
  rw [mapBar_qmk, pointBar_qmk, pointBar_qmk, point_map]

lemma mapBar_liftP (a : A.atPt X.r) :
    c.mapBar n f (c.liftP X n a) = c.liftP Y n (A.mapPt f.ψ f.r a) := by
  obtain ⟨q,rfl⟩ := c.pointBar_surjective X n a
  rw [← pointBar_mapBar, liftP_pointBar, liftP_pointBar, map_nsmul]

@[simp] lemma mapBar_id (q : c.Qbar X n) :
    c.mapBar n (.id X) q = q := by
  obtain ⟨q,rfl⟩ := c.qmk_surjective X n q
  simp [mapBar_qmk, (c.locLaw X).map_id]

lemma mapBar_mapBar (g : Y.Map Z) (q : c.Qbar X n) :
    c.mapBar n g (c.mapBar n f q) = c.mapBar n (g.comp f) q := by
  obtain ⟨q,rfl⟩ := c.qmk_surjective X n q
  simp [mapBar_qmk, (c.mapLaw f).map_map Z.good]

end

variable {n} {e : ℕ} (h : e ≤ n)

def qdown : c.Qbar X n →+ c.Qbar X e :=
  c.qdesc X n (c.qmk X e) (by
    intro x
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_comm, mul_smul, pow_qmk_ins, smul_zero])

@[simp] lemma qdown_qmk (q : c.Q X.s) :
    c.qdown X h (c.qmk X n q) = c.qmk X e q := rfl

lemma qdown_insBar (x : m.Idx → ModPower p X.T n) :
    c.qdown X h (c.insBar X n x) = c.insBar X e (vdown p h x) := by
  obtain ⟨x,rfl⟩ := vmk_surjective p n x
  simp

lemma pointBar_qdown (q : c.Qbar X n) :
    c.pointBar X e (c.qdown X h q) = c.pointBar X n q := by
  obtain ⟨q,rfl⟩ := c.qmk_surjective X n q
  simp

lemma qdown_mapBar {X Y : Probe p π} (f : X.Map Y) (q : c.Qbar X n) :
    c.qdown Y h (c.mapBar n f q) = c.mapBar e f (c.qdown X h q) := by
  obtain ⟨q,rfl⟩ := c.qmk_surjective X n q
  simp

end Package
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
