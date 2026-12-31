module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Evaluation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.MatBD.MatBound

/-!
# Small assay arrows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Assay

open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} (s : Assay F B)
  {X Y Z W : s.C} {A D E A' D' : Row s.C}

lemma small_zero : s.Small (0 : Mor X Y) := by
  rw [Small, show s.ev (0 : Mor X Y) = fun _ => 0 from funext (s.ev_zero X Y)]
  exact MatBD.zero

lemma small_aid : s.Small (aid X) := by
  rw [Small, show s.ev (aid X) = fun _ => 1 from funext (s.ev_aid X)]
  exact MatBD.one

lemma small_inl : s.Small (bip.inl : Mor X (bip X Y)) :=
  MatBD.zero_one fun _ _ _ => by rw [ev_inl]; split <;> simp
lemma small_inr : s.Small (bip.inr : Mor Y (bip X Y)) :=
  MatBD.zero_one fun _ _ _ => by rw [ev_inr]; split <;> simp
lemma small_fst : s.Small (bip.fst : Mor (bip X Y) X) :=
  MatBD.zero_one fun _ _ _ => by rw [ev_fst]; split <;> simp
lemma small_snd : s.Small (bip.snd : Mor (bip X Y) Y) :=
  MatBD.zero_one fun _ _ _ => by rw [ev_snd]; split <;> simp

namespace Small
variable {s} {f g : Mor X Y}

lemma matBD (hf : s.Small f) : MatBD .slow (s.ev f) := hf

lemma seq {g : Mor Y Z} (hf : s.Small f) (hg : s.Small g) : s.Small (f ≫ₐ g) := by
  rw [Small, funext (s.ev_seq f g)]
  exact hg.matBD.mul hf (s.size _)

lemma neg (hf : s.Small f) : s.Small (-f) := by
  rw [Small, funext (s.ev_neg f)]
  exact hf.matBD.neg

lemma add (hf : s.Small f) (hg : s.Small g) : s.Small (f + g) := by
  rw [Small, funext (s.ev_add f g)]
  exact hf.matBD.add hg

lemma sub (hf : s.Small f) (hg : s.Small g) : s.Small (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma lift {g : Mor X Z} (hf : s.Small f) (hg : s.Small g) : s.Small (bip.lift f g) :=
  (hf.seq s.small_inl).add (hg.seq s.small_inr)

lemma desc {g : Mor Z Y} (hf : s.Small f) (hg : s.Small g) : s.Small (bip.desc f g) :=
  (s.small_fst.seq hf).add (s.small_snd.seq hg)

lemma map {g : Mor Z W} (hf : s.Small f) (hg : s.Small g) : s.Small (bip.map f g) :=
  (s.small_fst.seq hf).lift (s.small_snd.seq hg)

lemma tensor (a : A.Same A') (d : D.Same D')
    {f : Mor A.obj A'.obj} {g : Mor D.obj D'.obj}
    (hf : s.Small f) (hg : s.Small g) : s.Small (f ⊗ₐ g) :=
  hf.matBD.entrywise_mul hg fun K i j => by
    obtain ⟨⟨m,i,i'⟩,rfl⟩ := (s.mulI _ _ K).surjective i
    obtain ⟨⟨_,j,j'⟩,rfl⟩ := (s.mulI _ _ K).surjective j
    rw [s.ev_tMap a d]
    split
    · exact .inr ⟨i,j,i',j',rfl⟩
    · exact .inl rfl

end Small

lemma small_mark (same : A.Same D) {M} (h : MatBD .slow M) :
    s.Small (s.mark same M h.fast) := by
  rw [Small, ev_mark]; exact h

lemma smallIso_refl : s.SmallIso (.refl X) := ⟨s.small_aid,s.small_aid⟩

namespace SmallIso

variable {s} {e : IsoA X Y}

lemma hom (he : s.SmallIso e) : s.Small e.hom := he.1
lemma inv (he : s.SmallIso e) : s.Small e.inv := he.2
lemma symm (he : s.SmallIso e) : s.SmallIso e.symm := ⟨he.2,he.1⟩
lemma trans {g : IsoA Y Z} (he : s.SmallIso e) (hg : s.SmallIso g) :
    s.SmallIso (e.trans g) := ⟨he.hom.seq hg.hom,hg.inv.seq he.inv⟩

lemma bip {g : IsoA Z W} (he : s.SmallIso e) (hg : s.SmallIso g) :
    s.SmallIso (bip.iso e g) := ⟨he.hom.map hg.hom,he.inv.map hg.inv⟩

lemma tensor (a : A.Same A') (d : D.Same D')
    {f : IsoA A.obj A'.obj} {g : IsoA D.obj D'.obj}
    (hf : s.SmallIso f) (hg : s.SmallIso g) : s.SmallIso (f.tensor g) :=
  ⟨hf.hom.tensor a d hg.hom,hf.inv.tensor a.symm d.symm hg.inv⟩

end SmallIso

lemma smallIso_of_perm (e : IsoA X Y)
    (h : ∀ K j, ∃ i, ∀ r, s.ev e.hom K r j = if r = i then 1 else 0) :
    s.SmallIso e := by
  constructor
  · exact MatBD.zero_one fun K i j => by
      obtain ⟨x,hx⟩ := h K j
      rw [hx i]; split <;> simp
  · apply MatBD.zero_one
    intro K i j
    obtain ⟨k,hk⟩ : ∃ k, s.ev e.hom K j k ≠ 0 := by
      by_contra! hn
      simpa [Matrix.mul_apply, hn] using
        congrArg (fun M => M j j) (s.ev_mul_inv e K)
    obtain ⟨x,hx⟩ := h K k
    rw [hx j] at hk
    split at hk
    · subst x
      have hp := congrArg (fun M => M i k) (s.ev_inv_mul e K)
      simp [Matrix.mul_apply, hx, Matrix.one_apply] at hp
      rw [hp]; split <;> simp
    · exact (hk rfl).elim

lemma small_tAssoc (A D E : Row s.C) : s.SmallIso (tAssoc A.obj D.obj E.obj) :=
  s.smallIso_of_perm _ fun K j => by
    obtain ⟨⟨n,j,k⟩,rfl⟩ := (s.mulI (A * D) E K).surjective j
    obtain ⟨⟨m,i,j⟩,rfl⟩ := (s.mulI A D K).surjective j
    exact ⟨_, fun _ => s.ev_tAssoc ..⟩

lemma small_tBraid (A D : Row s.C) : s.SmallIso (tBraid A.obj D.obj) :=
  s.smallIso_of_perm _ fun K j => by
    obtain ⟨⟨m,i,j⟩,rfl⟩ := (s.mulI A D K).surjective j
    exact ⟨_, fun _ => s.ev_tBraid ..⟩

lemma small_tLUnit (A : Row s.C) : s.SmallIso (tLUnit A.obj) :=
  s.smallIso_of_perm _ fun K j => by
    obtain ⟨⟨m,i,j⟩,rfl⟩ := (s.mulI 1 A K).surjective j
    exact ⟨_, fun _ => s.ev_tLUnit ..⟩

lemma small_tRUnit (A : Row s.C) : s.SmallIso (tRUnit A.obj) :=
  s.smallIso_of_perm _ fun K j => by
    obtain ⟨⟨m,i,j⟩,rfl⟩ := (s.mulI A 1 K).surjective j
    exact ⟨_, fun _ => s.ev_tRUnit ..⟩

/-- Row isomorphism by permutations of realization indices. -/
def perm (same : A.Same D) (e : ∀ K, s.I A.obj K ≃ s.I D.obj K) : A.Iso D :=
  s.markIso same
    (fun K => Matrix.of fun i j => if i = e K j then 1 else 0)
    (fun K => Matrix.of fun i j => if i = (e K).symm j then 1 else 0)
    (MatBD.zero_one fun _ _ _ => by rw [Matrix.of_apply]; split <;> simp)
    (MatBD.zero_one fun _ _ _ => by rw [Matrix.of_apply]; split <;> simp)
    (fun K => by ext; simp [Matrix.mul_apply, Matrix.one_apply])
    (fun K => by ext; simp [Matrix.mul_apply, Matrix.one_apply])

lemma ev_perm_hom (same : A.Same D) (e) K i j :
    s.ev (s.perm same e).hom K i j = if i = e K j then 1 else 0 := by
  simp [perm]

lemma ev_perm_inv (same : A.Same D) (e) K i j :
    s.ev (s.perm same e).inv K i j = if i = (e K).symm j then 1 else 0 := by
  simp [perm]

lemma small_perm (same : A.Same D) (e) : s.SmallIso (s.perm same e).toIsoA :=
  s.smallIso_of_perm _ fun _ _ => ⟨_, fun _ => s.ev_perm_hom ..⟩

lemma exists_smallIso (same : A.Same D) (dim : A.dim = D.dim) :
    ∃ e : A.Iso D, s.SmallIso e.toIsoA :=
  ⟨_, s.small_perm same (fun K => Fintype.equivOfCardEq (s.card_eq same dim K))⟩

end Assay
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
