module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Record
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Word

/-!
# Controlled permutations

Given the spectator displacement input, prove `EA`. Simulate a controlled
permutation on C by four uses of a shear targeting B. Suffix gates on the
joint B,C,table register are free since that deck is a single full record.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Print
open Stamp OAI.NumberTheory.HeckeWeil.G Layout PP Filter
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology Classical

variable {I : Type 1}

abbrev Ctrl (A B : Rows I) := ∀ i, A i → (B i ≃ B i)

variable {A B C : Rows I}

def fst (c : Ctrl A B) : Ctrl A (B.prod C) :=
  fun i a => (c i a).prodCongr (.refl _)

def snd (c : Ctrl A C) : Ctrl A (B.prod C) :=
  fun i a => Equiv.prodCongr (.refl _) (c i a)

namespace Circuit

abbrev keys (B C : Rows I) : Rows I where
  carrier i := B i → (C i ≃ C i)

abbrev tailRows (B C : Rows I) := (B.prod C).prod (keys B C)

def lookup (B C : Rows I) : (tailRows B C).Gate (tailRows B C) :=
  fun _ => {
    toFun := fun ((b,c),q) => ((b, q b c),q)
    invFun := fun ((b,c),q) => ((b, (q b).symm c),q)
    left_inv := fun _ => Prod.ext (Prod.ext rfl (Equiv.symm_apply_apply ..)) rfl
    right_inv := fun _ => Prod.ext (Prod.ext rfl (Equiv.apply_symm_apply ..)) rfl }

def update (p : Ctrl B C) : (tailRows B C).Gate (tailRows B C) :=
  fun i => Equiv.prodCongr (.refl _) {
    toFun := fun q b => (q b).trans (p i b)
    invFun := fun q b => (q b).trans (p i b).symm
    left_inv := fun _ => funext fun _ => Equiv.ext fun _ => Equiv.symm_apply_apply ..
    right_inv := fun _ => funext fun _ => Equiv.ext fun _ => Equiv.apply_symm_apply .. }

abbrev rows (A B C : Rows I) := (A.prod (B.prod C)).prod (keys B C)

def fetch (f : ∀ i, A i → B i) : (rows A B C).Gate (rows A B C) :=
  fun i => {
    toFun := fun ((a,b,c),q) => ((a,b, q (f i a) c),q)
    invFun := fun ((a,b,c),q) => ((a,b, (q (f i a)).symm c),q)
    left_inv := fun _ => Prod.ext (Prod.ext rfl (Prod.ext rfl (Equiv.symm_apply_apply ..))) rfl
    right_inv := fun _ => Prod.ext (Prod.ext rfl (Prod.ext rfl (Equiv.apply_symm_apply ..))) rfl }

def offset (B C : Rows I) [∀ i, AddCommGroup (B i)] :
    (tailRows B C).Gate (tailRows B C) :=
  ctrl (fun _ (b,_) => {
    toFun := fun q t => q (t - b)
    invFun := fun q t => q (t + b)
    left_inv := fun q => funext fun t => congrArg q (add_sub_cancel_right t b)
    right_inv := fun q => funext fun t => congrArg q (sub_add_cancel t b) })

variable [∀ i, AddCommGroup (B i)]

theorem simulate (f : ∀ i, A i → B i) (p : Ctrl B C) :
    Simulation (B := B.prod C) (keys B C) (fun _ => True)
      (ctrl (fst (fun i a => Equiv.addRight (f i a))))
      (ctrl (snd (fun i a => p i (f i a)))) 4 := by
  let E := (rows A B C).Gate (rows A B C)
  let free (g : E) := ∃ h : (tailRows B C).Gate (tailRows B C), True ∧ onSuffix A h = g
  let g : E := (ctrl (fst (fun i a => Equiv.addRight (f i a)))).prod (.refl _)
  let F : E := fetch f
  have suffix (h) : Word free g (onSuffix A h) 0 := .free ⟨_, trivial, rfl⟩
  have w : Word free g F 2 := by
    have o := (suffix (offset B C)).trans .letter
    refine Eq.mp (congrArg (Word free g · 2) ?_) ((o.trans (suffix (lookup B C))).trans o.symm)
    funext i
    apply Equiv.ext
    rintro ⟨⟨a,b,c⟩,q⟩
    change
      ((a, b + f i a + -f i a, q (b + f i a - b) c),
        (fun t => q (t + (b + f i a + -f i a) - b))) = ((a,b,q (f i a) c),q)
    simp
  have u := suffix (update p)
  refine Eq.mp (congrArg (Word free g · 4) ?_) (((w.symm.trans u).trans w).trans u.symm)
  funext i
  apply Equiv.ext
  rintro ⟨⟨a,b,c⟩,q⟩
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
  · exact congrArg (p i (f i a)) ((q (f i a)).apply_symm_apply c)
  · exact funext fun t => Equiv.ext fun x => (p i t).symm_apply_apply (q t x)

end Circuit

/-! ## Adding a spectator to a displacement -/

section
variable {F : Frame} {W : Web F} {a b : F}

def disp (x : W a) (g : a ⟶ᵍ a) := dist x (g ▷ᵍ x)

lemma disp_act (x : W a) (g : a ⟶ᵍ a) (h : b ⟶ᵍ b) (m : a ⟶ᵍ b)
    (e : g ≫ᵍ m = m ≫ᵍ h) : disp (m ▷ᵍ x) h = disp x g := by
  rw [disp, ← W.act_seq, ← e, W.act_seq, W.dist_act, disp]

lemma disp_left (x : W a) (g : a ⟶ᵍ a) (y : W b) :
    disp (x ⊗ᵍ y) (g ⊠ᵍ F.id b) = disp x g := by simp [disp]
end

variable [Nonempty I] {τ : Type} {L M N : Layout τ}
section
variable {W : Web (book I τ)}

abbrev testing (L M : Layout τ) (f : Ctrl A B) :
    (shelf A L ▣ shelf B M) ⟶ᵍ (shelf A L ▣ shelf B M) :=
  (ctrl f, .refl _)

def changeBy (x : W (shelf A L)) (y : W (shelf B M)) (f : Ctrl A B) :=
  disp (x ⊗ᵍ y) (testing L M f)

variable (x : W (shelf A L)) (y : W (shelf B M)) (z : W (shelf C N))

lemma change_fst (f : Ctrl A B) :
    changeBy (M := M ++ₗ N) (B := B.prod C) x (y ⊗ᵍ z) (fst f) =
      changeBy x y f := by
  refine (congrArg (disp · _) (W.act_assoc x y z).symm).trans ?_
  refine (disp_act _ ((testing L M f) ⊠ᵍ (book I τ).id _) _ _ ?_).trans (disp_left ..)
  refine Prod.ext rfl ?_
  change (((Hom.refl (L ++ₗ M)).append (.refl N)).trans _) = Hom.trans _ _
  have he : (Hom.refl (L ++ₗ M)).append (.refl N) = .refl _ := by
    ext i; cases i <;> rfl
  rw [he]
  rfl

lemma change_snd (f : Ctrl A C) :
    changeBy (M := M ++ₗ N) (B := B.prod C) x (y ⊗ᵍ z) (snd f) =
      changeBy x z f := by
  refine Eq.trans ?_ (change_fst x z y f)
  let g := (book I τ).id (shelf A L) ⊠ᵍ (book I τ).swap (shelf C N) (shelf B M)
  have e : g ▷ᵍ (x ⊗ᵍ z ⊗ᵍ y) = x ⊗ᵍ y ⊗ᵍ z := by simp [g]
  refine (congrArg (disp · _) e.symm).trans ?_
  exact disp_act _ (testing L (N ++ₗ M) (fst f)) _ _ rfl

end

namespace Printer
variable {K : Type} [Field K] [CharZero K] {S : Setup K I} {D : Decor τ} (F : Printer S D)

def roll (Z : Rows I) (v : I → Plane) : F.Y Z empty :=
  F.pad empty (F.tape Z v 0)

/-- Use `roll` as spectator in permutation control. -/
def Monitor : Prop :=
  ∀ ⦃A B : Rows I⦄ ⦃L M⦄ (x : F.W (shelf A L)) ⦃y : F.Y B M⦄, F.Hot y →
    ∀ ⦃v : I → Plane⦄, Tendsto v S.u (𝓝 0) →
      ∀ (Z : Rows I) (f g : Ctrl A B) ⦃k⦄,
        Simulation Z (fun e => F.permY e (.refl _) (F.prodY y (F.roll Z v)) =
          F.prodY y (F.roll Z v)) (ctrl f) (ctrl g) k →
        changeBy x (F.pt B M y) g ≤ k * changeBy x (F.pt B M y) f

variable [F.Ink] [F.Core]

lemma ea (h : F.Monitor) : F.EA where
  control {A B C} _ {L} x f p {v} hv {s t} hb hc := by
    let b := F.pad empty (F.tape B v s)
    let c := F.pad empty (F.tape C v t)
    have hotb : F.Hot b := F.hot_pad _ hb
    have hotc : F.Hot c := F.hot_pad _ hc
    change changeBy x (F.pt _ _ c) _ ≤ 16 * changeBy x (F.pt _ _ b) _
    rw [← change_fst x (F.pt _ _ b) (F.pt _ _ c), ← change_snd x (F.pt _ _ b) (F.pt _ _ c),
      ← Core.pt_prod hotb hotc]
    refine (h x (Core.hot_prod hotb hotc) hv (Circuit.keys B C) _ _
      ((Circuit.simulate f p).mono ?_)).trans ?_
    · intro e _
      unfold b c roll
      rw [← F.pad_prod, ← F.pad_prod, F.prod_tape hv, F.prod_tape hv,
        ← F.pad_perm, F.perm_tape hv]
    · exact mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg

end Printer
end OAI.NumberTheory.BSD.RADCOM.Print
