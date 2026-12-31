module

public import OAI.NumberTheory.Langlands.AG.Mesh.Groth
public import OAI.NumberTheory.Langlands.AG.Mesh.CD.Tensor

/-!
# Cap by a perfect diagram
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Mesh

variable {k : Type} [CommRing k] {X Y : Mesh k}

namespace Groth

variable {a b c : MD X → Prop}
variable {P Q R : CD X}

section

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {v : CD X → V}

/-- Descend an additive invariant on complexes. -/
def descent (w : Wide a) (h : CD.Additive a v) : Groth a →ₗ[ℚ] V :=
  lift (h.single w)

lemma descent_cl (w : Wide a) (h : CD.Additive a v) {M} (m : a M) :
    descent w h (cl a M) = v (M.single 0) :=
  lift_cl (h.single w) m

lemma descent_euler (w : Wide a) (h : CD.Additive a v) (p : CD.Good a P) :
    descent w h (euler a P) = v P :=
  ((additive_euler w).post (descent w h).toAddMonoidHom).unique w h
    (fun _ m => by simpa [euler_single w.replete m] using descent_cl w h m) p

end

variable (wa : Wide a) (wb : Wide b) (wc : Wide c)

lemma euler_qi (wa : Wide a) (p : CD.Good a P) {f : P ⟶ Q} (h : CD.QI f) :
    euler a P = euler a Q :=
  (additive_euler wa).eq p h

/-- Tensor action. -/
def cap (wa : Wide a) (wb : Wide b) (p : CD.Perf P) (hp : CD.Acts a b P) :
    Groth a →ₗ[ℚ] Groth b :=
  descent wa ((additive_euler wb).tensor p hp)

lemma cap_euler (p : CD.Perf P) (hp : CD.Acts a b P) (q : CD.Good a Q) :
    cap wa wb p hp (euler a Q) = euler b (Q.tensor P) :=
  descent_euler wa ((additive_euler wb).tensor p hp) q

lemma cap_cl (p : CD.Perf P) (hp : CD.Acts a b P) {M} (m : a M) :
    cap wa wb p hp (cl a M) = euler b ((M.single 0).tensor P) :=
  descent_cl wa ((additive_euler wb).tensor p hp) m

lemma cap_cl_left (p : CD.Perf P) (hp : CD.Acts a b P) {M} (m : a M) :
    cap wa wb p hp (cl a M) = euler b (P.tensor (M.single 0)) := by
  rw [cap_cl _ _ p hp m]
  obtain ⟨_,e⟩ := CD.tensor_comm (M.single 0) P
  exact euler_qi wb (hp (CD.good_single wa m _)) e

lemma cap_triangle (p : CD.Perf P) (q : CD.Perf Q) (r : CD.Perf R)
    (hp : CD.Acts a b P) (hq : CD.Acts a b Q) (hr : CD.Acts a b R)
    (t : CD.Triangle P Q R) :
    cap wa wb q hq = cap wa wb p hp + cap wa wb r hr := by
  refine ext fun M m => ?_
  rw [LinearMap.add_apply, cap_cl _ _ p hp m, cap_cl _ _ q hq m, cap_cl _ _ r hr m]
  have h := CD.good_single wa m 0
  exact (additive_euler wb).tensor_right wb (hp h) (hq h) (hr h) t

lemma cap_eq (p : CD.Perf P) (q : CD.Perf Q)
    (hp : CD.Acts a b P) (hq : CD.Acts a b Q)
    {f : P ⟶ Q} (e : CD.Eqv f) :
    cap wa wb p hp = cap wa wb q hq := by
  refine ext fun M m => ?_
  rw [cap_cl _ _ p hp m, cap_cl _ _ q hq m]
  have h : CD.Eqv (CD.Hom.tensor (𝟙 (M.single 0)) f) :=
    fun _ x => (BComplex.isEqv_id _).tensor (e x)
  exact euler_qi wb (hp (CD.good_single wa m _)) h.qi

lemma cap_unit (p : CD.Perf (CD.unit X)) (hp : CD.Acts a a (CD.unit X)) :
    cap wa wa p hp = LinearMap.id := by
  refine ext fun M m => ?_
  rw [cap_cl_left _ _ p hp m, LinearMap.id_apply]
  obtain ⟨_,e⟩ := CD.tensor_lun (M.single 0)
  rw [← euler_qi wa (CD.good_single wa m _) e, euler_single wa.replete m]

lemma cap_tensor (p : CD.Perf P) (q : CD.Perf Q)
    (t : CD.Perf (P.tensor Q)) (ht : CD.Acts a c (P.tensor Q))
    (hq : CD.Acts a b Q) (hp : CD.Acts b c P) :
    cap wa wc t ht = (cap wb wc p hp).comp (cap wa wb q hq) := by
  refine ext fun M m => ?_
  rw [LinearMap.comp_apply, cap_cl_left _ _ t ht m, cap_cl_left _ _ q hq m]
  have h := CD.good_single wa m 0
  have hg {P Q : CD X} {a} (w : Wide a) (g : CD.Good a (P.tensor Q)) :
      CD.Good a (Q.tensor P) :=
    let ⟨_,e⟩ := CD.tensor_comm P Q
    (e.good w).mp g
  obtain ⟨_,e⟩ := CD.tensor_assoc P Q (M.single 0)
  obtain ⟨_,e'⟩ := CD.tensor_comm (Q.tensor (M.single 0)) P
  rw [cap_euler _ _ p hp (hg wb (hq h)),
    euler_qi wc (hp (hg wb (hq h))) e',
    euler_qi wc (hg wc (ht h)) e]

end Groth

def MD.Hom.pull (u : X.Map Y) {M N} (f : M ⟶ N) :
    MD.pull u M ⟶ MD.pull u N :=
  ⟨fun _ => f.app _, fun a => f.nat (u.arr a)⟩

lemma MD.SES.pull {M N O} (h : MD.SES M N O) (u : X.Map Y) :
    MD.SES (M.pull u) (N.pull u) (O.pull u) :=
  let ⟨f,g,e⟩ := h
  ⟨f.pull u,g.pull u,fun _ _ => e _⟩

namespace Groth

variable {a b : MD X → Prop} {a' b' : MD Y → Prop}

def pull (u : Y.Map X) (r : Replete a) (g : ∀ M, a M → a' (M.pull u)) :
    Groth a →ₗ[ℚ] Groth a' :=
  lift (f := fun M => cl a' (M.pull u)) {
    vanish v := vanish (fun _ _ => v _)
    ses m n o h := ses (g _ m) (g _ n) (g _ o) (h.pull u)
    eq {_ _ f} m h := eq (f := f.pull u)
      (g _ m) (g _ ((r.bij h).mp m)) (fun _ _ => h _) }

lemma pull_cl (u : Y.Map X) (r : Replete a) (g : ∀ M, a M → a' (M.pull u))
    {M} (m : a M) :
    pull u r g (cl a M) = cl a' (M.pull u) := lift_cl _ m

lemma map_euler {V : Type*} [AddCommGroup V] [Module ℚ V] (f : Groth a →ₗ[ℚ] V)
    {P} (p : CD.Good a P) :
    f (euler a P) = CD.euler (fun M => f (cl a M)) P := by
  unfold euler CD.euler CD.alt
  dsimp only
  rw [map_finsum]
  · simp_rw [map_smul]
  · exact CD.finite_support p.1 fun _ v => by rw [vanish v,smul_zero]

lemma pull_euler (u : Y.Map X) (r : Replete a) (g : ∀ M, a M → a' (M.pull u))
    {P} (p : CD.Good a P) :
    pull u r g (euler a P) = euler a' (P.pull u) := by
  rw [map_euler _ p]
  exact congrArg CD.alt (funext fun n => pull_cl u r g (p.2 n))

lemma pull_cap (u : Y.Map X) (wa : Wide a) (wb : Wide b) (wa' : Wide a') (wb' : Wide b')
    (ga : ∀ M, a M → a' (M.pull u)) (gb : ∀ M, b M → b' (M.pull u))
    {P} (p : CD.Perf P) (p' : CD.Perf (P.pull u))
    (hp : CD.Acts a b P) (hp' : CD.Acts a' b' (P.pull u)) (x : Groth a) :
    pull u wb.replete gb (cap wa wb p hp x) =
    cap wa' wb' p' hp' (pull u wa.replete ga x) := by
  induction x using induction with
  | cl M m =>
    rw [cap_cl _ _ _ _ m, pull_euler _ _ _ (hp (CD.good_single wa m _)),
      pull_cl _ _ _ m, cap_cl _ _ _ _ (ga _ m)]
    rfl
  | _ => simp [*]

end Groth
end Mesh
end OAI.NumberTheory.Langlands.AG
