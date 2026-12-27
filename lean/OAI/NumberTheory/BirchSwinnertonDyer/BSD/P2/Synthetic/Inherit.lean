module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Ready.Serve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Binary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Flexible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Tile
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Triple
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Synthetic

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C]
attribute [local instance] Abelian.hasFiniteBiproducts

open Subobject

/-- A strict subpair. -/
structure Nest (V W : PairSheet C) where
  inc : V.toFunctor ⟶ W.toFunctor
  cut {p q} (h : p ≤ q) : (W.cut h).pull (inc.app q) = V.cut h
  test (p x y) : (W.test p x y).pull (inc.app p) = V.test p x y

namespace Nest

variable {V W : PairSheet C} (N : Nest V W)

private lemma swap_test (V : PairSheet C) (p x y) :
    V.swap.test p x y = V.test p.swap y x := by
  rw [PairSheet.test_eq, PairSheet.test_eq, sup_comm]
  rfl

@[instance_reducible]
def swap : Nest V.swap W.swap where
  inc := {
    app p := N.inc.app p.swap
    naturality _ _ g := N.inc.naturality (homOfLE ⟨g.le.2, g.le.1⟩) }
  cut h := N.cut ⟨h.2,h.1⟩
  test p x y := by rw [swap_test, swap_test]; exact N.test ..

lemma lower (p a) : (W.lower p a).pull (N.inc.app p) = V.lower p a :=
  N.cut _

variable [SubobjectComplete C]

lemma vanish (p s) : (W.vanish p s).pull (N.inc.app p) = V.vanish p s := by
  simp only [PairSheet.vanish_eq, pull_iInf, N.test]

include N in
lemma pullback {s} {p q} (h : p ≤ q)
    (e : (W.vanish q s).pull (W.incl h) = W.vanish p s) :
    (V.vanish q s).pull (V.incl h) = V.vanish p s := by
  have g : V.incl h ≫ N.inc.app q = N.inc.app p ≫ W.incl h := N.inc.naturality _
  rw [← N.vanish, ← pull_comp, g, pull_comp, e, N.vanish]


end Nest

variable [Length C] [Length.Complete C]
variable {I : Type} [Fintype I]

namespace Nest

variable {e : Bool ≃ I} {V W : PairSheet C} {N : Nest V W}
variable {R S : ChDiagram (Divisor I) (Ind C)} {c k : ℝ}
variable {L : PairChart V R e} {M : PairChart W S e}
variable (st : Stat R c) (st' : Stat S k) (h : Compatible N.inc L M)
include st st' h

lemma correct (hw : M.Correct) : L.Correct := by
  intro p s hc
  rw [← h.single st st', hw _ s hc, N.vanish]

lemma guard (v : V.HasLengths c) (w : W.HasLengths k) (cv : L.Correct) (cw : M.Correct)
    {P Q : Rx} {A : Pole} (s : P.Split Q A) {p} (ha : (P+Q).Apron p)
    (gw : W.lower p (0,A) ≤ W.kernel p P ⊔ W.kernel p Q) :
    V.lower p (0,A) ≤ V.kernel p P ⊔ V.kernel p Q := by
  have hz := h.two st st' s ha
  rw [cv.read_rxCut st v, cv.read_rxCut st v, cw.read_rxCut st' w, cw.read_rxCut st' w] at hz
  rw [← hz,← N.lower]
  exact pull_mono _ gw

lemma inherits (w : W.IsTight k) (v : V.HasLengths c) :
    V.IsTight c ∧ (W.HasGuard → V.HasGuard) := by
  have cw := M.correct st' w
  have cv := correct st st' h cw
  refine ⟨cv.tight st v ?_, ?_⟩
  · exact fun s _ _ le => N.pullback le (w.pullback s.2 s.val.smooth le)
  · intro g P Q A s
    filter_upwards [g s,Rx.eventually_apron (P+Q) s.sum.smooth] with p gp ha
    exact guard st st' h v w.lengths cv cw s ha gp

end Nest

/-! ## Both orientations -/

section
omit [Length C] [Length.Complete C]
variable {V W : PairSheet C} {e : Bool ≃ I}
variable {R S : ChDiagram (Divisor I) (Ind C)}

def flipEnum (e : Bool ≃ I) := (Equiv.swap false true).trans e

omit [Fintype I] in
lemma flipRect (e : Bool ≃ I) (p : Pole × Pole) :
    (pairRect e).obj p.swap = (pairRect (flipEnum e)).obj p := by
  rw [pairRect_obj,pairRect_obj]
  apply congrArg
  funext i
  obtain ⟨b,rfl⟩ := e.surjective i
  cases b <;> simp [pairP, flipEnum]

def PairChart.swap (L : PairChart V R e) : PairChart V.swap R (flipEnum e) where
  iso := NatIso.ofComponents
    (fun p => L.atPair p.swap ≪≫ (H0 R).mapIso (eqToIso (flipRect _ _))) fun {p q} g => by
      have h : p.swap ≤ q.swap := ⟨g.le.2, g.le.1⟩
      change Ind.yoneda.map (V.incl h) ≫ (L.atPair q.swap).hom ≫ (H0 R).map _ =
        ((L.atPair p.swap).hom ≫ (H0 R).map _) ≫ (H0 R).map _
      rw [L.atPair_naturality_assoc, Category.assoc, ← (H0 R).map_comp, ← (H0 R).map_comp]
      rfl

omit [Fintype I] in
theorem Compatible.swap {N : Nest V W} {L : PairChart V R e} {M : PairChart W S e}
    (h : Compatible N.inc L M) : Compatible N.swap.inc L.swap M.swap := by
  obtain ⟨U,f,g,fr,ses,sq⟩ := h
  refine ⟨U,f,g,fr,ses,fun p => ?_⟩
  change Ind.yoneda.map (N.inc.app p.swap) ≫ (M.atPair p.swap).hom ≫ (H0 S).map _ =
    ((L.atPair p.swap).hom ≫ (H0 R).map _) ≫ _
  rw [← Category.assoc,sq,Category.assoc,← (secMap f).naturality,Category.assoc]

end

/-- Inheritance of sharpness. -/
theorem Nest.sharp {V W : PairSheet C} {N : Nest V W}
    {e : Bool ≃ I} {R S : ChDiagram (Divisor I) (Ind C)}
    {L : PairChart V R e} {M : PairChart W S e} {c k : ℝ}
    (st : Stat R c) (st' : Stat S k) (h : Compatible N.inc L M)
    (w : W.IsSharp k) (v : V.HasLengths c) : V.IsSharp c :=
  let t := inherits st st' h w.toIsTight v
  ⟨t.1, t.2 w.guardRule, (inherits st st' h.swap w.toIsTight.swap v.swap).2 w.guardSwap⟩

/-! ## Strictness on the wire level -/

section
omit [Length.Complete C]

open Rect

omit [Length C] in
private lemma image_eq_ker {X Y Z : C} {i : X ⟶ Z} {q : Z ⟶ Y} (h : Ses i q) :
    imageSubobject i = kernelSubobject q := by
  let A := kernelSubobject q
  refine le_antisymm ((image_le_kernel_iff ..).mpr h.zero) ?_
  obtain ⟨g,hg⟩ := h.lift A.arrow ((le_kernel_iff ..).mp le_rfl)
  change A ≤ _
  rw [← A.image_arrow, ← hg]
  exact imageSubobject_comp_le ..

/-- Automatic strictness of subdiagram inclusions. -/
theorem strict_cut {U W : Wire C} {r f : ℝ} (v : U.HasLengths r) (w : W.HasLengths f)
    (i : U.toFunctor ⟶ W.toFunctor) (mono : ∀ p, Mono (i.app p))
    {p q} (h : p ≤ q) :
    pull (i.app q) (W.cut h) = U.cut h := by
  rw [Sheet.cut_eq_image,Sheet.cut_eq_image]
  change pull (i.app q) (imageSubobject (W.toFunctor.go h)) = imageSubobject (U.toFunctor.go h)
  rcases le_total (mass p + 0) 0 with hp|hp
  · rw [((binary v).zero _ hp).eq_of_src (U.toFunctor.go h) 0,
      ((binary w).zero _ hp).eq_of_src (W.toFunctor.go h) 0,
      imageSubobject_zero,imageSubobject_zero,pull_bot,kernel_eq_bot_iff.mpr (mono _)]
  obtain ⟨_,_,t,ht⟩ := critical_tile h hp
  have a := (binary v).duo t.flip ht
  have b := (binary w).duo t.flip ht
  rw [image_eq_ker a.ses, image_eq_ker b.ses, ← kernel_comp,
    ← a.snd_natural b _ _ _ (i.go_naturality _) (i.go_naturality _),
    kernel_comp, kernel_eq_bot_iff.mpr (mono _), pull_bot]

end

open MonoidalCategory
variable [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {u v : Bool → Label W}

abbrev mixedPair (u : Bool → Label W) : PairSheet C :=
  (u false).wire.tensor (u true).wire

abbrev mixedRate (u : Bool → Label W) := (u false).factor * (u true).factor

section
omit [Length.Complete C]

omit [MonoidalCategory C] [TensorExact C] in
private lemma label_mono {x y : Label W} (h : x ≤ y) (p) :
    Mono ((Label.toward h).app p) :=
  mono_of_mono_fac (Label.toward_inc h p)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Label

def pairTo (h : u ≤ v) : (mixedPair u).toFunctor ⟶ (mixedPair v).toFunctor where
  app p := (toward (h false)).app p.1 ⊗ₘ (toward (h true)).app p.2
  naturality p q g := by
    change ((u false).wire.map (homOfLE g.le.1) ⊗ₘ (u true).wire.map (homOfLE g.le.2)) ≫ _ =
      _ ≫ ((v false).wire.map (homOfLE g.le.1) ⊗ₘ (v true).wire.map (homOfLE g.le.2))
    rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      (toward (h false)).naturality,(toward (h true)).naturality]

omit [Length C] in
private lemma test_eq (U V : Wire C) (p) (x y : Tick) :
    PairSheet.test (U.tensor V) p x y =
      (U.cut (sub_le_self p.1 x.nonneg)).tensor (⊤ : Subobject (V.obj p.2)) ⊔
      (⊤ : Subobject (U.obj p.1)).tensor (V.cut (sub_le_self p.2 y.nonneg)) := by
  rw [PairSheet.test_eq, U.tensor_cut, U.tensor_cut]
  simp

omit [Length C] in
private lemma curtain {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (A : Subobject X') (B : Subobject Y') :
    pull (f ⊗ₘ g) (A.tensor ⊤ ⊔ (⊤ : Subobject X').tensor B) =
      (A.pull f).tensor ⊤ ⊔ (⊤ : Subobject X).tensor (B.pull g) := by
  have h : A.tensor ⊤ ⊔ (⊤ : Subobject X').tensor B =
      kernelSubobject (A.proj ⊗ₘ B.proj) := by rw [kernel_tensor, kernel_proj, kernel_proj]
  rw [h, ← kernel_comp, tensorHom_comp_tensorHom, kernel_tensor,
    kernel_comp,kernel_comp,kernel_proj,kernel_proj]

omit [MonoidalCategory C] [TensorExact C] in
private lemma label_cut {x y : Label W} (h : x ≤ y) {p q} (g : p ≤ q) :
    pull ((toward h).app q) (y.wire.cut g) = x.wire.cut g :=
  strict_cut x.lengths y.lengths _ (label_mono h) g

def pairNest (h : u ≤ v) : Nest (mixedPair u) (mixedPair v) where
  inc := pairTo h
  cut {p q} g := by
    have := label_mono (h false) q.1
    have := label_mono (h true) q.2
    unfold mixedPair
    rw [Sheet.tensor_cut, Sheet.tensor_cut]
    change pull ((toward (h false)).app _ ⊗ₘ (toward (h true)).app _) _ = _
    rw [pull_tensor_mono, label_cut, label_cut]
  test p x y := by
    unfold mixedPair
    rw [test_eq,test_eq]
    change pull ((toward (h false)).app _ ⊗ₘ (toward (h true)).app _) _ = _
    rw [curtain,label_cut,label_cut]

end

/-! ## Reading a mixed table -/

variable [SymmetricCategory C]

section

omit [Length.Complete C]

local notation "P" => pairP (Equiv.refl Bool)

def duo (u : Bool → Label W) (p) : (mix u).obj (P p) ≅ (mixedPair u).obj p :=
  twoFactor _

lemma duo_eq (h : u ≤ v) (p) :
    (pairTo h).app p ≫ (duo v p).inv = (duo u p).inv ≫ mixTo h (P p) := by
  rw [← cancel_mono (duo v p).hom, ← cancel_epi (duo u p).hom]
  simp
  exact (twoFactor_natural (fun b => (Label.toward (h b)).app _)).symm

def pairAction (u : Bool → Label W) :
    (monotone_pairP (Equiv.refl Bool)).functor ⋙ mix u ≅ (mixedPair u).toFunctor :=
  NatIso.ofComponents (duo u) fun {_ _} g =>
    twoFactor_natural (fun b => (u b).wire.incl (monotone_pairP (Equiv.refl Bool) g.le b))

def Mixed.chart (S : Mixed u) : PairChart (mixedPair u) S.R (Equiv.refl Bool) where
  iso := (Functor.isoWhiskerRight (pairAction u).symm _) ≪≫
    Functor.associator .. ≪≫ Functor.isoWhiskerLeft _ S.rect ≪≫ (Functor.associator ..).symm

omit [SymmetricCategory C] in
lemma Mixed.pairStat (S : Mixed u) : Stat S.R (mixedRate u) := by
  simpa only [Fintype.prod_bool,mixedRate, mul_comm (u false).factor] using S.stat

lemma Mixed.chart_hom (S : Mixed u) (p) :
    (S.chart.atPair p).hom = Ind.yoneda.map (duo u p).inv ≫ (S.rect.app (P p)).hom := by
  change _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [Category.id_comp,Category.comp_id]
  rfl

lemma Menu.compatible (m : Menu W Bool) (h : u ≤ v) :
    Compatible (pairNest h).inc (m.sys u).chart (m.sys v).chart := by
  obtain ⟨q⟩ := m.quotient h
  refine ⟨_,m.map h,q.b,q.frame,⟨⟨q.zero,q.exact.exact⟩,q.exact.mono_f,q.exact.epi_g⟩,fun p => ?_⟩
  rw [Mixed.chart_hom, Mixed.chart_hom]
  change Ind.yoneda.map ((pairTo h).app p) ≫ _ = _
  erw [← Functor.map_comp_assoc,duo_eq,Functor.map_comp,Category.assoc,← m.compat,
    Category.assoc]
  rfl

end

variable [Length.Multiplicative C]

omit [SymmetricCategory C] [Length.Complete C] in
lemma mixed_lengths (u : Bool → Label W) : (mixedPair u).HasLengths (mixedRate u) := by
  intro p
  rw [mixedPair, Sheet.tensor_obj,len_tensor,(u false).lengths,(u true).lengths,mixedRate]
  ring

theorem Ready.sharpPair (h : Ready W f) (u : Bool → Label W) :
    (mixedPair u).IsSharp (mixedRate u) := by
  obtain ⟨m⟩ := h.menu Bool
  let v (_ : Bool) := h.top
  have le : u ≤ v := fun b => h.le_top _
  exact Nest.sharp (m.sys u).pairStat (m.sys v).pairStat
    (m.compatible le) h.sharp (mixed_lengths u)

/-- The compact-kernel identification on any mixed pair. -/
theorem Mixed.realizes (S : Mixed u) (h : Ready W f) :
    S.chart.Realizes :=
  (S.chart.correct S.pairStat (h.sharpPair u).toIsTight).realizes S.pairStat

end Synthetic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
