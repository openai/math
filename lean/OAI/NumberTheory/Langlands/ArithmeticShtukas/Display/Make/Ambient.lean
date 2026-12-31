module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Hall
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Cyl

/-!
Storage on haze. Lifting inners and handles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb
local notation "see" => U.pass bb

variable {X Y Z : (U.brew fun _ => B).N} {d : ℝ}
local notation "K0" => Choir.dewning P a U
local notation "G" => a.g.bconst B
local notation "aa" => fun _ : I => a.g.brew (fun _ => B)
local notation "A" => U.brew aa

section Store
variable (a)
omit [B.Central]

def mark : (E).S.Move → (A).S.Move :=
  U.map fun _ m => a.g.cls fun _ => m

def flag : (E).S.Region → (A).S.Region :=
  U.map fun _ r => a.g.cls fun _ => r

lemma flag_compl (r : (E).S.Region) : flag a rᶜ = (flag a r)ᶜ := by
  obtain ⟨r, rfl⟩ := U.cls_surjective r
  rfl

lemma mark_one : mark a (1 : (E).S.Move) = 1 := rfl

lemma mark_mul (m n : (E).S.Move) : mark a (m*n) = mark a m * mark a n := by
  obtain ⟨m, rfl⟩ := U.cls_surjective m
  obtain ⟨n, rfl⟩ := U.cls_surjective n
  rfl

lemma mark_agree {r : (E).S.Region} {m n} (h : (E).S.Agree r m n) :
    (A).S.Agree (flag a r) (mark a m) (mark a n) := by
  obtain ⟨m, rfl⟩ := U.cls_surjective m
  obtain ⟨n, rfl⟩ := U.cls_surjective n
  obtain ⟨r, rfl⟩ := U.cls_surjective r
  apply (U.store_agree (fun _ => (a.g.brew fun _ => B).S)
    (fun i => a.g.cls fun _ => r i) (fun i => a.g.cls fun _ => m i)
    (fun i => a.g.cls fun _ => n i)).mpr
  filter_upwards [(U.store_agree (fun _ => B.S) r m n).mp h] with i hi
  exact (a.g.store_agree (fun _ => B.S) _ _ _).mpr (.of_forall fun _ => hi)

lemma mark_apart {m n} (h : Disjoint ((E).S.act m ⊤) ((E).S.act n ⊤)) :
    Disjoint ((A).S.act (mark a m) ⊤) ((A).S.act (mark a n) ⊤) := by
  obtain ⟨m, rfl⟩ := U.cls_surjective m
  obtain ⟨n, rfl⟩ := U.cls_surjective n
  have g := (U.cls_disjoint (fun i => B.S.act (m i) ⊤)
    (fun i => B.S.act (n i) ⊤)).mp h
  apply (U.cls_disjoint
    (fun i => a.g.cls fun _ => B.S.act (m i) ⊤)
    (fun i => a.g.cls fun _ => B.S.act (n i) ⊤)).mpr
  filter_upwards [g] with i hi
  exact (a.g.cls_disjoint _ _).mpr (.of_forall fun _ => hi)

end Store

section Form

omit [B.Central] [Brew] [Serre.Available.{0}] in
lemma ink_tiny {X Y : B.N} (s : Ink P X Y) :
    ∃ r, B.S.Tiny r ∧ ∀ {m n}, B.S.Agree r m n →
      (Stencil.move P m).ink s = (Stencil.move P n).ink s := by
  obtain ⟨r, hr, h⟩ := s.poly.tiny
  refine ⟨r, hr, fun g => ?_⟩
  simp only [Stencil.move]
  congr 1
  exact funext fun z => h z g

omit [B.Central] [Brew] [Serre.Available.{0}] in
lemma form_tiny {X : B.N} (f : Form P X d) :
    ∃ r, B.S.Tiny r ∧ ∀ {m n}, B.S.Agree r m n → f.move m = f.move n := by
  obtain ⟨r, hr, gr⟩ := ink_tiny f.M
  obtain ⟨s, hs, gs⟩ := ink_tiny f.R
  refine ⟨_, B.S.tiny_sup hr hs, fun h => ?_⟩
  rw [Form.move, Form.move, Stencil.form, Stencil.form,
    gr (h.mono le_sup_left), gs (h.mono le_sup_right)]

def Panel.move (f : Panel P U X d) (m : I → B.S.Move) : Panel P U X d :=
  ⟨fun i => (f.cell i).move (m i)⟩

namespace Panel
variable [ExtensionKit.{0, 0}] (a) (f : Panel P U X d)

lemma fog_move (m : I → B.S.Move) :
    (f.move m).fog a = (A).R.moveSb (mark a (U.bmove bb m)) (f.fog a) := by
  let n (i : I) := a.g.bmove (fun _ => B) (fun _ => m i)
  unfold fog Choir.value
  rw [show mark a _ = U.bmove aa n from rfl, ← U.bsub_move]
  refine congrArg _ (funext fun i => ?_)
  change ((f.cell i).move (m i)).val (dew P a) =
    (a.g.brew fun _ => B).R.moveSb (n i) ((f.cell i).val (dew P a))
  rw [← bsub_dew, ← bsub_dew, ← a.g.bsub_move]
  exact congrArg _ (funext fun z => (f.cell i).val_move ..)

lemma fog_cyl (Z : (E).N) :
    (f.cyl Z).fog a = (A).R.cyl ((K0).F Z) (f.fog a) := by
  unfold fog Choir.value
  rw [← U.bsub_cyl]
  refine congrArg _ (funext fun i => ?_)
  change ((f.cell i).cyl (see i Z)).val (dew P a) =
    (a.g.brew fun _ => B).R.cyl (G (see i Z)) ((f.cell i).val (dew P a))
  rw [← bsub_dew, ← bsub_dew, ← a.g.bsub_cyl]
  exact congrArg _ (funext fun z => (f.cell i).val_cyl ..)

lemma fog_tiny :
    ∃ r, (E).S.Tiny r ∧ ∀ {m n}, (E).S.Agree r m n →
      (A).R.moveSb (mark a m) (f.fog a) = (A).R.moveSb (mark a n) (f.fog a) := by
  choose s hs h using fun i => form_tiny (f.cell i)
  refine ⟨U.cls s, (U.store_tiny _ s).mpr (.of_forall hs), ?_⟩
  intro m n g
  obtain ⟨m, rfl⟩ := U.cls_surjective m
  obtain ⟨n, rfl⟩ := U.cls_surjective n
  erw [← f.fog_move, ← f.fog_move]
  apply U.bsub_congr_ae
  filter_upwards [(U.store_agree _ s m n).mp g] with i hi
  dsimp only [move]
  rw [h i hi]

end Panel
end Form

namespace Hall
variable (M : Hall P a U)
local notation "λ₀" => M.room.mm

local notation "F" => Choir.F K0

variable (P a X) in
private def doubled
    (f : ∀ i, B.W.Mat (see i X) (see i X)) :
    (A).W.Mat (F X) (F X) :=
  U.bmat aa (F X) (F X) fun i =>
    a.g.bmat (fun _ => B) (G (see i X)) (G (see i X)) fun _ => f i

private lemma doubled_cancel (f : ∀ i, B.W.Mat (see i X) (see i X))
    (g : ∀ i, B.W.Mat (see i X) (see i X)) (h : ∀ i, f i ≫ₐ g i = aid _) :
    doubled P a X f ≫ₐ doubled P a X g = aid _ := by
  unfold doubled
  rw [← U.bmat_seq, ← U.bmat_aid]
  refine congrArg _ (funext fun i => ?_)
  rw [← a.g.bmat_seq]
  refine Eq.trans ?_ (a.g.bmat_aid _ (G (see i X)))
  exact congrArg _ (funext fun _ => h i)

private lemma hit (f : ∀ i, B.W.Mat (see i X) (see i X)) :
    ∃ w : M.W.Mat X X, (λ₀).app w = doubled P a X f :=
  M.riff (fun i => .const (f i))

lemma liver {r} (hr : (E).S.Tiny r) :
    ∃ X : (E).N, M.W.rank X = 1 ∧
      ∃ w : M.W.Mat X X, (A).R.stored.IsHandle (flag a r) ((λ₀).app w) := by
  obtain ⟨t, rfl, ht⟩ := U.store_tiny_lift (fun _ => B.S) hr
  choose x hx y hy using fun i => B.handles (t i) (ht i)
  let X := U.feed bb x ⟨1, .of_forall fun i => (hx i).le⟩
  obtain ⟨w, hw⟩ := M.hit (X := X) y
  refine ⟨X, ?_, w, ?_⟩
  · exact tendsto_nhds_unique ((U.tendsto_brew_rank bb X).congr hx) tendsto_const_nhds
  · rw [hw]
    apply (U.brew_running aa).isHandle (F X) (fun i => a.g.cls fun _ => t i)
    exact .of_forall fun i => (a.g.brew_running _).isHandle (G (x i)) _ _ (.of_forall fun _ => hy i)

local notation "u" => tUnit (Cloud.N E)
local notation "s" => B.W.wire (tUnit B.N)

/-- Tiny changes have inner witnesses in the hall inducing even the
ambient move. -/
lemma heart {r} (hr : (E).S.Tiny r) {m} (hm : (E).S.Agree rᶜ m 1) :
    ∃ w : IsoA (M.W.wire u) (M.W.wire u),
      (A).R.stored.Supports (flag a r) ((λ₀).app w.hom) ∧
      (A).R.stored.Induces (mark a m) ((λ₀).app w.hom) := by
  obtain ⟨t, rfl, ht⟩ := U.store_tiny_lift (fun _ => B.S) hr
  obtain ⟨m, rfl⟩ := U.cls_surjective m
  have : Nonempty (IsoA s s) := ⟨.refl _⟩
  obtain ⟨v, hv⟩ := U.eventually_exists.mp
    (((U.store_agree (fun _ => B.S) (fun i => (t i)ᶜ) m 1).mp hm).mono fun i hi =>
      B.R.stored.exists_induces (ht i) hi)
  obtain ⟨w, hw⟩ := M.hit (X := u) fun i => (v i).hom
  obtain ⟨z, hz⟩ := M.hit (X := u) fun i => (v i).inv
  refine ⟨⟨w, z, ?_, ?_⟩, ?_, ?_⟩
  · apply M.room.injective
    rw [MatMap.app_seq, hw, hz, MatMap.app_aid]
    exact doubled_cancel _ _ fun i => (v i).hom_inv
  · apply M.room.injective
    rw [MatMap.app_seq, hw, hz, MatMap.app_aid]
    exact doubled_cancel _ _ fun i => (v i).inv_hom
  · dsimp only
    rw [hw]
    apply U.supports_bmat aa (F u) (F u) _ (fun i => a.g.cls fun _ => t i)
    filter_upwards [hv] with i hi
    exact a.g.supports_bmat _ _ _ _ _ (.of_forall fun _ => hi.1)
  · dsimp only
    rw [hw]
    apply (U.brew_running aa).induces (F u) (fun i => a.g.cls fun _ => m i)
    filter_upwards [hv] with i hi
    exact (a.g.brew_running _).induces _ _ _ (.of_forall fun _ => hi.2)

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
