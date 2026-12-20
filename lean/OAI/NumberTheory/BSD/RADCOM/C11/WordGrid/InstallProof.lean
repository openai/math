module
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Install
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Integral
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Post
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Decorate
import OAI.NumberTheory.BSD.RADCOM.C11.World.IntegralTen
import OAI.NumberTheory.BSD.RADCOM.Selector.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensors
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet

/-!
# Installing a grid

The spectator gives a valid integral grid by postcomposition:
first tensor link endomorphisms, then whiskering by stage (via unzip).
Decorate this using projectors from the stage's lane-stack decomposition,
on words tensor products thereof. Valid because checking compatibility
upon projecting to any lane suffices. Integral because projectors are.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.WordGrid

open Sheet Sheet.Arr Sheet.Ob Word WordEndMap

variable {C : Sheet}

private theorem inv_shift {a b f : C.Arr} (hf : f.Iso)
    (ta : a :ₒ f.src ⟶ f.src) (tb : b :ₒ f.tgt ⟶ f.tgt)
    (h : f ⊚ a = b ⊚ f) : a ⊚ f.inv = f.inv ⊚ b := by
  apply hf.mono.cancel (by wt) (by wt)
  rwₒ [← comp_assoc, h, comp_assoc, hf.comp_inv, comp_id,
    ← comp_assoc, hf.comp_inv, id_comp]

attribute [local wt] Ob.word_unary

variable [C.Tensor]
variable {α Λ U : Type} [Finite Λ] (s : C.Stack Λ) (Y : C.Ob)

private def p : Selector (s.total * Y).End Λ :=
  (s.tensorRight Y).selector

private def pw (I : Type) [Fintype I] : Selector ((s.total * Y).word I).End (I → Λ) :=
  ((s.tensorRight Y).word I).selector

variable {I : Type} [Fintype I]

private theorem arr_p (i) :
    (p s Y {i}).arr = (s.inc i ⊚ s.pr i) * Y.id := by
  rwₒ [p, Stack.arr_selector_singleton, Stack.tensorRight_inc,
    Stack.tensorRight_pr, ← comp_mul_comp, id_comp]

private theorem arr_pw (t : I → Λ) :
    (pw s Y I {t}).arr = Finset.univ.ten (fun i => (p s Y {t i}).arr) := by
  simp only [p, pw, Stack.arr_selector_singleton, Stack.word, Stack.tensors_inc, Stack.tensors_pr]
  exact ten_comp_ten (fun _ _ => by wt)

variable [C.Linear KB] [C.Compatible KB]

private theorem commute_letter (i b) :
    Commute (p s Y {i}) ((whisker s.total Y).letter b) := by
  apply Hom.ext
  rwₒ [Hom.arr_mul, Hom.arr_mul, arr_p, whisker_letter,
    ← comp_mul_comp, ← comp_mul_comp, comp_id, id_comp, comp_id, id_comp]

private theorem commute_word (t : I → Λ) (b) :
    Commute (pw s Y I {t}) ((whisker s.total Y).word I b) := by
  let u := unzipTen Finset.univ (fun _ : I => s.total) (fun _ => Y)
  let a := Finset.univ.ten (fun i => s.inc (t i) ⊚ s.pr (t i))
  have ta : a :ₒ s.total.word I ⟶ s.total.word I := ten_on (fun _ _ => by wt)
  have h : u ⊚ (pw s Y I {t}).arr = a * (Y.word I).id ⊚ u := by
    simp only [arr_pw, arr_p]
    unfold Ob.word; rw [id_ten]
    exact unzipTen_nat_on (fun _ _ => by wt) (fun _ _ => by wt)
  have hi := inv_shift (by wt) (by wt) (by wt) h
  apply Hom.ext
  rwₒ [Hom.arr_mul, Hom.arr_mul, whisker_word, ← comp_assoc, hi,
    comp_assoc, comp_assoc, comp_assoc, h, ← comp_assoc (a * _), ← comp_assoc (_ * b.arr),
    ← comp_mul_comp, ← comp_mul_comp, id_comp, id_comp, comp_id, comp_id]

variable {Y} (g : WordGrid Y α Unit)

local notation "G" => g.post (whisker s.total Y)

private def dl : (G).letter.Decoration Λ where
  P := p s Y
  commute _ := ⟨fun _ => commute_letter .., fun _ => commute_letter ..⟩

private def dw (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    ((G).word I).Decoration (I → Λ) where
  P := pw s Y I
  commute _ := ⟨fun _ => commute_word .., fun _ => commute_word ..⟩

private def decorate : WordGrid (s.total * Y) α Λ where
  letter := (dl s g).grid
  word I _ _ _ := (dw s g I).grid

variable {g} (hg : g.Valid)
include hg

private theorem valid : (decorate s g).Valid where
  unary := (dw s g _).reindex (dl s g) (hg.post _).unary _ (fun t => by
    rwₒ [comp_id, id_comp]
    simp only [dw, dl, arr_pw, Finset.ten_univ_unique _ ()]
    rfl)
  rename e := (dw s g _).reindex (dw s g _) ((hg.post _).rename e) _ (fun t => by
    refine inv_shift (by wt) (by wt) (by wt) ?_
    simp only [dw,arr_pw]
    exact reTen_nat_on e (fun i => (p s Y {t i}).on))
  split e := (dw s g _).isProd (dw s g _) (dw s g _) ((hg.post _).split e) _ (fun t => by
    refine inv_shift (by wt) (by wt) (by wt) ?_
    simp only [dw,arr_pw]
    exact splitTen_nat_on e (fun i => (p s Y {t i}).on))

private theorem result [C.Rectangle] [C.Length]
    (d : Words (s.total * Y) U) (law : d.Law)
    (lane : ∀ (i : Λ) (x : U), (d.letter x).Integral
      (s.total * Y).oneCol (s.total * Y).oneCol
      ((s.inc i ⊚ s.pr i) * Y.id))
    (hi : (G).Integral d) :
    ∃ g : WordGrid (s.total * Y) α Λ, g.Valid ∧ g.Integral d ∧
      (∀ i, (g.letter.lane {i}).arr = (s.inc i ⊚ s.pr i) * Y.id) ∧
      (∀ f, ∃ a : Y.End, (g.letter.zone f).arr = s.total.id * a.arr) ∧
      (∀ v, ∃ a : Y.End, (g.letter.σ v).arr = s.total.id * a.arr) := by
  have h := valid s hg
  refine ⟨_, h, h.integral ?_, ?_, ?_, ?_⟩
  · intro I _ _ _ x
    refine (dw s g I).integral (hi.word x) (law.law _) fun t => ?_
    simp only [dw,arr_pw]
    exact law.integral_ten fun i => by rw [arr_p]; exact lane ..
  · intro i
    simp only [decorate, Grid.Decoration.lane]
    exact arr_p ..
  · intro f
    refine ⟨g.letter.zone f, ?_⟩
    simp only [decorate, Grid.Decoration.zone]
    exact whisker_letter ..
  · intro v
    refine ⟨g.letter.σ v, ?_⟩
    simp only [decorate, Grid.Decoration.σ]
    exact whisker_letter ..

omit hg

public theorem install_service : InstallService where
  install l g hg s d law spec lane := by
    have v := hg.post (ofLink l)
    refine result s v d law lane ((v.post _).integral ?_)
    intro I _ _ _ x
    constructor
    · intro f
      simp only [post, Grid.post_B, whisker_word, ofLink_word]
      exact spec x ((g.word I).B f).on
    · intro a
      simp only [post, Grid.post_σ, whisker_word, ofLink_word]
      exact spec x ((g.word I).σ a).on

end OAI.NumberTheory.BSD.RADCOM.C11.WordGrid
