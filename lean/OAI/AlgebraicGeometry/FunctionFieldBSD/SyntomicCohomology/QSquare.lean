module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Qbar
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Square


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

abbrev _root_.OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal.Model.Mbar (m : Model p π U) (X : Probe p π)
    (n : ℕ) := m.Idx → ModPower p X.T n

def dbar : c.Qbar X n →+ m.Mbar X n :=
  c.qdesc X n ((vmk p n).comp (c.d X.s X.σ)) (fun _ => vpow_nsmul ..)

def θbar : c.Qbar X n →+ m.Mbar X n :=
  c.qdesc X n ((vmk p n).comp (c.θ X.s X.δ)) (fun _ => vpow_nsmul ..)

@[simp] lemma dbar_qmk (q : c.Q X.s) :
    c.dbar X n (c.qmk X n q) = vmk p n (c.d X.s X.σ q) := rfl

@[simp] lemma θbar_qmk (q : c.Q X.s) :
    c.θbar X n (c.qmk X n q) = vmk p n (c.θ X.s X.δ q) := rfl

def nablaHom : (m.Idx → X.T) →+ (m.Idx → X.T) :=
  AddMonoidHom.mk' (c.nabla X.s X.δ) (by
    intro x y
    unfold QCData.nabla
    rw [Matrix.mulVec_add, add_add_add_comm (X.δ ∘ x)]
    congr 1
    exact funext fun _ => map_add ..)

def botHom : (m.Idx → X.T) →+ (m.Idx → X.T) :=
  .id _ - AddMonoidHom.mk' (fun x => c.V X.s X.σ *ᵥ (X.σ ∘ x)) (by
    intro x y
    rw [← Matrix.mulVec_add]
    congr 1
    exact funext fun _ => map_add ..)

lemma botHom_apply (x : m.Idx → X.T) :
    c.botHom X x = x - c.V X.s X.σ *ᵥ (X.σ ∘ x) := rfl

def nablaBar : m.Mbar X n →+ m.Mbar X n :=
  vdesc p n ((vmk p n).comp (c.nablaHom X)) (fun _ => vpow_nsmul ..)

def botBar : m.Mbar X n →+ m.Mbar X n :=
  vdesc p n ((vmk p n).comp (c.botHom X)) (fun _ => vpow_nsmul ..)

@[simp] lemma nablaBar_vmk (x : m.Idx → X.T) :
    c.nablaBar X n (vmk p n x) = vmk p n (c.nabla X.s X.δ x) := by
  rw [nablaBar, vdesc_vmk]
  rfl

@[simp] lemma botBar_vmk (x : m.Idx → X.T) :
    c.botBar X n (vmk p n x) =
      vmk p n (x - c.V X.s X.σ *ᵥ (X.σ ∘ x)) := by
  rw [botBar, vdesc_vmk]
  rfl

lemma nablaBar_dbar (q : c.Qbar X n) :
    c.nablaBar X n (c.dbar X n q) = c.botBar X n (c.θbar X n q) := by
  obtain ⟨q,rfl⟩ := c.qmk_surjective X n q
  rw [dbar_qmk, θbar_qmk, nablaBar_vmk, botBar_vmk,
    (c.locLaw X).nabla_d _ X.frob X.rel]

@[simp] lemma dbar_liftP (a : A.atPt X.r) :
    c.dbar X n (c.liftP X n a) = 0 := by
  obtain ⟨q,rfl⟩ := c.pointBar_surjective X n a
  rw [liftP_pointBar, map_nsmul, vpow_nsmul]

@[simp] lemma θbar_liftP (a : A.atPt X.r) :
    c.θbar X n (c.liftP X n a) = 0 := by
  obtain ⟨q,rfl⟩ := c.pointBar_surjective X n a
  rw [liftP_pointBar, map_nsmul, vpow_nsmul]

def square : Syn.Square (m.Mbar X n) (m.Mbar X n) where
  top := (c.dbar X n).comp (c.insBar X n)
  left := (c.θbar X n).comp (c.insBar X n)
  right := c.nablaBar X n
  bot := c.botBar X n
  comm x := by simp only [AddMonoidHom.comp_apply, nablaBar_dbar]

lemma square_top (x : m.Mbar X n) :
    (c.square X n).top x = c.dbar X n (c.insBar X n x) := rfl

lemma square_left (x : m.Mbar X n) :
    (c.square X n).left x = c.θbar X n (c.insBar X n x) := rfl

lemma square_right : (c.square X n).right = c.nablaBar X n := rfl
lemma square_bot : (c.square X n).bot = c.botBar X n := rfl

lemma square_top_vmk (x : m.Idx → X.T) :
    (c.square X n).top (vmk p n x) =
      vmk p n (D p *ᵥ x - c.P X.s X.σ *ᵥ (X.σ ∘ x)) := by
  rw [square_top, insBar_vmk, dbar_qmk, (c.locLaw X).d_ins X.frob]

lemma square_left_vmk (x : m.Idx → X.T) :
    (c.square X n).left (vmk p n x) =
      vmk p n (c.nabla X.s X.δ (D p *ᵥ x)) := by
  rw [square_left, insBar_vmk, θbar_qmk, (c.locLaw X).θ_ins]

section

variable {n} {e : ℕ} (h : e ≤ n)

lemma dbar_qdown (q : c.Qbar X n) :
    c.dbar X e (c.qdown X h q) = vdown p h (c.dbar X n q) := by
  obtain ⟨q,rfl⟩ := c.qmk_surjective X n q
  simp

lemma θbar_qdown (q : c.Qbar X n) :
    c.θbar X e (c.qdown X h q) = vdown p h (c.θbar X n q) := by
  obtain ⟨q,rfl⟩ := c.qmk_surjective X n q
  simp

end

variable {X} {Y : Probe p π} (f : X.Map Y)

lemma dbar_mapBar (q : c.Qbar X n) :
    c.dbar Y n (c.mapBar n f q) = vmap p n f.φ (c.dbar X n q) := by
  obtain ⟨q,rfl⟩ := c.qmk_surjective X n q
  simp [(c.mapLaw f).d_map X.frob Y.frob f.σ]

lemma θbar_mapBar (q : c.Qbar X n) :
    c.θbar Y n (c.mapBar n f q) = vmap p n f.φ (c.θbar X n q) := by
  obtain ⟨q,rfl⟩ := c.qmk_surjective X n q
  simp [(c.mapLaw f).θ_map _ _ f.δ]

lemma P_map : (c.P X.s X.σ).map f.φ = c.P Y.s Y.σ :=
  (c.mapLaw f).P_map X.frob Y.frob f.σ

lemma G_map : (c.G X.s X.δ).map f.φ = c.G Y.s Y.δ :=
  (c.mapLaw f).G_map _ _ f.δ

lemma V_map : (c.V X.s X.σ).map f.φ = c.V Y.s Y.σ := by
  rw [QCData.V, Matrix.map_mul, P_map, map_E, QCData.V]

lemma nabla_map (x : m.Idx → X.T) :
    c.nabla Y.s Y.δ (f.φ ∘ x) = f.φ ∘ c.nabla X.s X.δ x := by
  funext i
  simp only [QCData.nabla, Pi.add_apply, comp_apply, map_add, f.δ, RingHom.map_mulVec, G_map]

lemma nablaBar_vmap (x : m.Mbar X n) :
    c.nablaBar Y n (vmap p n f.φ x) = vmap p n f.φ (c.nablaBar X n x) := by
  obtain ⟨x,rfl⟩ := vmk_surjective p n x
  rw [vmap_vmk, nablaBar_vmk, nabla_map, nablaBar_vmk, vmap_vmk]

lemma botBar_vmap (x : m.Mbar X n) :
    c.botBar Y n (vmap p n f.φ x) = vmap p n f.φ (c.botBar X n x) := by
  obtain ⟨x,rfl⟩ := vmk_surjective p n x
  rw [vmap_vmk, botBar_vmk, botBar_vmk, vmap_vmk]
  congr 1
  have : f.φ ∘ X.σ ∘ x = Y.σ ∘ f.φ ∘ x :=
    funext fun i => DFunLike.congr_fun f.σ _
  funext i
  simp only [comp_apply, Pi.sub_apply, map_sub, RingHom.map_mulVec, V_map, this]

lemma square_top_vmap (x : m.Mbar X n) :
    (c.square Y n).top (vmap p n f.φ x) = vmap p n f.φ ((c.square X n).top x) := by
  rw [square_top, square_top, ← mapBar_insBar, dbar_mapBar]

lemma square_left_vmap (x : m.Mbar X n) :
    (c.square Y n).left (vmap p n f.φ x) = vmap p n f.φ ((c.square X n).left x) := by
  rw [square_left, square_left, ← mapBar_insBar, θbar_mapBar]

end Package
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
