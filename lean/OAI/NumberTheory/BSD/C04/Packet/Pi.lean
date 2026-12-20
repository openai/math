module
public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.C04.Packet.DPi
public import OAI.NumberTheory.BSD.C04.Wall.Pi
public import OAI.NumberTheory.BSD.C04.Slot.API
import OAI.NumberTheory.BSD.C03.Place.Spec
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.Central.Arith.Selector
import OAI.NumberTheory.BSD.C04.Herm.Order

/-!
# Finite sums of packet systems

Componentwise, including on reductions (using naturality of crossings).
Each of the inequalities in `Valid` is additive for these sums; we give
the measurement lemmas separately, as we also need the case where only
aggregate bounds are available (grading).
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.BSD OAI.NumberTheory.BSD.AC

variable {α : Type}

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable [Finite α] {A : AC} [A.Tensor] [A.RFExact]
    {pr : Set Nat.Primes} {V : PlaceEnv A pr} {X Y : α → (rfStage V).Obj}

theorem Hom.rf_piMap (f : ∀ i, X i ⟶ₒ Y i) :
    (piMap f).rf = BDiag.Hom.piMap (fun i => (f i).rf) := by
  refine BDiag.pi_ext (X := fun i => (Y i).rf) fun i => ?_
  change _ = _ ∘ᴰ BDiag.Hom.pi _
  rw [BDiag.piEval_pi]
  rw [← rf_eval, ← rf_eval, ← rf_comp, ← rf_comp]
  rfl

theorem rf_single [DecidableEq α] (X : α → (rfStage V).Obj) (i : α) :
    (single X i).rf = BDiag.single (fun j => (X j).rf) i := by
  refine BDiag.pi_ext (X := fun i => (X i).rf) fun j => ?_
  rcases eq_or_ne j i with rfl|h
  · rw [BDiag.piEval_single, ← rf_eval, ← Hom.rf_comp,
        show eval X j ∘ₒ single X j = (X j).id from
          DFunLike.ext _ _ (single_apply_same j), rf_id]
  · rw [BDiag.piEval_single_of_ne _ h, ← rf_eval, ← Hom.rf_comp,
        show eval X j ∘ₒ single X i = 0 from
          DFunLike.ext _ _ (single_apply_of_ne h), Hom.rf_zero]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

section Fixed

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr}

theorem AC.Place.mem_spec_pi [Finite α] (v : A.Place) (t : ℝ)
    (B : α → A.Bundle) (u : ∀ i, (B i).Cut) {x} :
    x ∈ v.spec t (Bundle.pi B) (Cut.pi u) ↔
      ∀ i, (Bundle.eval B i).red v t x ∈ v.spec t (B i) (u i) := by
  rw [v.spec_pi, Hom.mem_comap, Cut.mem_pi]
  rfl

theorem LocalPanel.pi [Finite α] {G : Type*} {a : ℝ}
    {B : α → A.Bundle} {y : (i : α) → G → ℝ → (B i).DCut}
    (ha : 0 < a) (h : ∀ i, LocalPanel V (B i) a (y i)) :
    LocalPanel V (Bundle.pi B) a (fun g d => DCut.pi fun i => y i g d) where
  pos := ha
  mono g _ _ hle := DCut.pi_le_pi.mpr fun i => (h i).mono g hle
  good g d := (Bundle.good_pi B).mpr fun i => (h i).good g d

  law s d := by
    let := Fintype.ofFinite α
    rw [← DCut.pi_finset_sup s (fun g i => y i g (d g)), DCut.len_pi, Bundle.rank_pi,
      Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => (h i).law s d)
  spread p t ht s d he := by
    let l := (((V.place p).red t).piIso (fun i => (B i).obj)).dmapIso
    let q (g : G) (i) := toDual ((V.place p).spec t (B i) (ofDual (y i g (d g))))
    refine Eq.trans (b := s.sup (l ∘ fun g => DCut.pi (q g))) ?_ ?_
    · refine congrArg s.sup (funext fun g => ?_)
      exact congrArg toDual ((V.place p).spec_pi t B fun i => ofDual (y i g (d g)))
    rw [← map_finset_sup, ← DCut.pi_finset_sup]
    rw [show (fun i => s.sup (fun g => q g i)) = (fun _ => ⊤) from
      funext fun i => (h i).spread p ht s d he, DCut.pi_top, map_top]

variable [SlotAPI]

/-- Naturality of a crossing selected at a sector. -/
theorem BDiag.Pre.natural_sel_cross
    {X Y : RDiag A pr} (h : X.Pre V) (k : Y.Pre V) (f : X ⟶ᴰ Y)
    {p : pr} {x : A.BarePlace} (hx : (V.place p).Branch x)
    {B C : Box} {t : ℝ} (e : CrossSpec p t B C) (w : ℝ) :
    (f.slot C w).red (V.place p) t ∘ₒ (x.sel _ ∘ₒ X.cross (V.place p) t B C w) =
      (x.sel _ ∘ₒ Y.cross (V.place p) t B C w) ∘ₒ (f.slot B w).red (V.place p) t := by
  rw [← Hom.assoc, hx.sel_natural ((V.place p).isLocal_red ..)
        ((V.place p).isLocal_red ..),
    Hom.assoc, Hom.assoc, h.natural_cross k f (h.hasCross p e) (k.hasCross p e)]

variable [Finite α] {R : α → RDiag A pr} {rel : Relabel V}

theorem PacketLaw.pi {ι : Type*} {a : ι → ℝ} {y : ∀ i, PacketData ι (R i)}
    (ha : ∀ k, 0 < a k)
    (u : (BDiag.pi R).Pre V) (r : ∀ i, (R i).Pre V)
    (hr : ∀ p j x g f, rel p j x g f → (V.place p).Branch x)
    (h : ∀ i, PacketLaw V rel ι (R i) a (y i)) :
    PacketLaw V rel ι (BDiag.pi R) a
      (fun B w k g d => DCut.pi fun i => y i B w k g d) where
  one k := {
    law B w := LocalPanel.pi (ha k) (fun i => (h i).law B w k)
    res e w g d := by
      apply Hom.map_le.mpr
      exact fun _ hx i => Hom.map_le.mp ((h i).one k |>.res e w g d) (hx i)
    rad B p _ _ e g d := by
      apply Hom.map_le.mpr
      exact fun _ hx i => Hom.map_le.mp ((h i).one k |>.rad B p e g d) (hx i)
    cross p j t ht B C e w x g f hgf d := by
      apply Hom.map_le.mpr
      intro z hz
      refine ((V.place p).mem_spec_pi t (fun i => (R i).slot C w)
        (fun i => ofDual (y i C w k g d))).mpr (fun i => ?_)
      have hz' := ((V.place p).mem_spec_pi t (fun i => (R i).slot B w)
        (fun i => ofDual (y i B w k f d))).mp hz i
      change (((BDiag.piEval R i).slot C w).red (V.place p) t ∘ₒ
        (x.sel _ ∘ₒ (BDiag.pi R).cross (V.place p) t B C w)) z ∈ _
      rw [u.natural_sel_cross (r i) _ (hr _ _ _ _ _ hgf) e.spec]
      exact Hom.map_le.mp ((h i).one k |>.cross p ht e w hgf d) hz'
  }
  pair B w j k hne g f d c := by
    let := Fintype.ofFinite α
    change (Bundle.pi (fun i => (R i).slot B w)).rank * _ * _ ≤
      len (DCut.pi _ ⊓ DCut.pi _)
    rw [← DCut.pi_inf, DCut.len_pi, Bundle.rank_pi, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (h i).pair B w hne g f d c

end Fixed

private theorem red_disjoint {A : AC} [A.Tensor] [Finite α] (v : A.Place) (t : ℝ)
    {B D : α → A.Bundle} (u : ∀ i, (D i).Cut) (f : ∀ i, B i ⟶ᵦ D i)
    (h : ∀ i, v.spec t (D i) (u i) ⊓ ((f i).red v t).range = ⊥) :
    v.spec t (Bundle.pi D) (Cut.pi u) ⊓ ((Bundle.Hom.piMap f).red v t).range = ⊥ := by
  apply bot_unique
  rintro x ⟨hx, hx'⟩
  obtain ⟨y, rfl⟩ := Hom.mem_range.mp hx'
  apply Cut.mem_bot.mpr
  apply ((v.red t).piIso (fun i => (D i).obj)).injective
  rw [map_zero]
  funext i
  apply Cut.mem_bot.mp
  rw [← h i]
  refine ⟨(v.mem_spec_pi t D u).mp hx i,
    Hom.mem_range.mpr ⟨(Bundle.eval B i).red v t y, ?_⟩⟩
  have e := calc
    ((f i).red v t) ∘ₒ ((Bundle.eval B i).red v t) =
      ((f i) ∘ᵦ Bundle.eval B i).red v t := by rw [Bundle.Hom.red_comp]
    _ = (Bundle.eval D i ∘ᵦ Bundle.Hom.piMap f).red v t := rfl
    _ = _ := Bundle.Hom.red_comp ..
  exact DFunLike.congr_fun e y

theorem ArithSys.FrobTest.branch {S : ArithSys} {E p i x g f}
    (h : S.FrobTest E p i x g f) : (S.place p).Branch x := by
  rcases h with ⟨_, _, _, v, rfl, _⟩
  exact S.branch v

namespace PacketSys

variable [RFClosed] {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]

section
variable [Finite α]

@[implicit_reducible]
def pi (X : α → PacketSys S E ι) : PacketSys S E ι where
  W A := (S.R E).pi (fun i => (X i).W A)
  D := WallAct.pi (fun i => (X i).D)
  Y A B w v g d := DCut.pi fun i => (X i).Y A B w v g d

variable (X : α → PacketSys S E ι)

@[acproj] theorem pi_W (A) :
    (pi X).W A = (S.R E).pi (fun i => (X i).W A) := rfl

@[acproj] theorem pi_R (A) :
    (pi X).R A = BDiag.pi (fun i => (X i).R A) := rfl

@[acproj] theorem pi_slot (A B w) :
    (pi X).slot A B w = Bundle.pi (fun i => (X i).slot A B w) := rfl

theorem pi_D : (pi X).D = WallAct.pi (fun i => (X i).D) := rfl

theorem pi_Y (A B w v g d) :
    (pi X).Y A B w v g d = DCut.pi fun i => (X i).Y A B w v g d := rfl

theorem Respects.pi {X : α → PacketSys S E ι} {A C}
    {f : ∀ i, (X i).W A ⟶ₒ (X i).W C} (h : ∀ i, (X i).Respects (f i)) :
    (PacketSys.pi X).Respects (A := A) (C := C) (Hom.piMap f) := by
  intro B w v g d
  rw [Hom.rf_piMap]
  apply Hom.map_le.mpr
  exact fun _ hx i => Hom.map_le.mp (h i B w v g d) (hx i)

theorem Complement.pi {X : α → PacketSys S E ι} {A B w v}
    (h : ∀ i, (X i).Complement A B w v) :
    (PacketSys.pi X).Complement A B w v := by
  intro s hs j g C e
  dsimp only
  rw [pi_D, WallAct.pi_single_run, Hom.rf_piMap]
  let d := (A.span (v.vec ℚ) : ℝ) - (s.val : ℝ)
  let u (i) := ofDual ((X i).Y A B w v g d)
  let f (i) := (((X i).D.single (v.wall j) s).run C A).rf.slot B w
  constructor
  · change Cut.pi u ⊓ (Hom.piMap (fun i => (f i).fiber)).range = ⊥
    rw [Cut.piMap_range, ← Cut.pi_inf]
    exact (congrArg Cut.pi (funext fun i => (h i s hs j g C e).1)).trans Cut.pi_bot
  · exact fun p _ ht => red_disjoint _ _ u f (fun i => (h i s hs j g C e).2 p ht)

end

theorem Base.pi [SlotAPI] [Fintype α] {X : α → PacketSys S E ι} {m : PktMode} {c : α → ℝ}
    (h : ∀ i, (X i).Base m (c i)) :
    (PacketSys.pi X).Base m (∑ i, c i) where
  wall := {
    vol A := by
      rw [pi_W, vol_pi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (h i).vol A
    cover ha hab A := WallAct.CoverAt.pi fun i => (h i).wall.cover ha hab A
  }
  triangle hm := WallAct.Triangle.pi fun i => (h i).triangle hm
  respects p A C := Respects.pi fun i => (h i).respects p A C
  off hv A B w g d := (congrArg DCut.pi (funext fun i => (h i).off hv A B w g d)).trans DCut.pi_bot
  neg A B w v g d := congrArg DCut.pi (funext fun i => (h i).neg A B w v g d)
  packets {κ A v} hv := PacketLaw.pi (R := fun i => (X i).R A)
    (fun j => Rat.cast_pos.mpr (hv.pd.pd.span_pos ((v j).vec_ne_zero _)))
    ((PacketSys.pi X).pre A) (fun i => (X i).pre A) (fun _ _ _ _ _ => ArithSys.FrobTest.branch)
    (fun i => (h i).packets hv)
  complement hA _ hv B w := Complement.pi fun i => (h i).complement hA hv B w
  mix hm _ ha hd B w _ _ hne g f _ _ h₁ h₂ := by
    rw [pi_Y, pi_Y, pi_Y, ← DCut.pi_inf]
    exact DCut.pi_le_pi.mpr fun i => (h i).mix hm ha hd B w hne g f h₁ h₂

end PacketSys

section Grid

variable {T : AC} {κ : Type*}

theorem pktCell_good [Finite κ] (U : T.Bundle) (a : κ → ℝ)
    (y : κ → Dyad → ℝ → U.DCut)
    (h : ∀ i g d, U.DGood (y i g d)) (n : ℕ) (g : κ → Dyad) :
    U.DGood (pktCell a y n g) := by
  let := Fintype.ofFinite κ
  unfold Bundle.DGood pktCell
  rw [ofDual_iInf, ← Finset.sup_univ_eq_iSup]
  apply Finset.sup_induction U.good_bot (fun _ hx _ hy => hx.sup hy)
  exact fun i _ => h i _ _

theorem pktCell_pi {C : Stage} [C.Full] [Finite α] {X : α → C.Obj} (a : κ → ℝ)
    (y : ∀ i, κ → Dyad → ℝ → (X i).DCut) (n : ℕ) (g : κ → Dyad) :
    pktCell a (fun j f d => DCut.pi fun i => y i j f d) n g =
      DCut.pi (fun i => pktCell a (y i) n g) :=
  (DCut.pi_iInf _).symm

variable [Fintype α]

theorem AC.Bundle.fee_dpi (B : α → T.Bundle) {u : ∀ i, (B i).DCut}
    (h : ∀ i, (B i).DGood (u i)) :
    (Bundle.pi B).fee (DCut.pi u) = ∑ i, (B i).fee (u i) := by
  unfold Bundle.fee
  rw [DCut.ofDual_pi, Bundle.mass_pi, Bundle.price_pi B h, Finset.sum_sub_distrib]

theorem PacketGrid.pi [Fintype κ] {K : ℝ} {B : Box} {U : α → T.Bundle} {a : κ → ℝ}
    {y : ∀ i, κ → Dyad → ℝ → (U i).DCut}
    (hy : ∀ i j f d, (U i).DGood (y i j f d))
    (h : ∀ i, PacketGrid K B (U i) a (y i)) :
    PacketGrid K B (Bundle.pi U) a (fun j f d => DCut.pi fun i => y i j f d) := by
  intro n hn g hg
  rw [pktCell_pi a y, Bundle.fee_dpi U (fun i => pktCell_good _ _ _ (hy i) n g),
    DCut.len_pi, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h i hn g hg

end Grid

namespace Diagonal

variable {A : Stage} [A.Tensor] {G : Type*} {X : α → A.Obj} {Y : A.Obj}
    (age : ∀ i, ℝ → (X i).DCut) (v : ∀ i, G → ℝ → (X i).DCut)
    (z : G → ℝ → Y.DCut)

theorem Tile.cut_pi [Finite α] (q : Tile G) :
    q.cut (fun u => DCut.pi fun i => age i u)
      (fun g d => DCut.pi fun i => v i g d) z =
      (piTens X Y).dmapIso (DCut.pi fun i => q.cut (age i) (v i) z) := by
  unfold cut
  rw [← DCut.pi_inf, DCut.pi_tens]
  rfl

variable [Fintype α]

theorem gap_pi {ι : Type*} (s : Finset ι) (q : ι → Tile G) (u : ℝ) :
    gap (s.sup fun k => (q k).cut (fun t => DCut.pi fun i => age i t)
      (fun g d => DCut.pi fun i => v i g d) z)
      ((DCut.pi fun i => age i u) ⊗ᵈ (⊤ : Y.DCut)) =
      ∑ i, gap (s.sup fun k => (q k).cut (age i) (v i) z)
        (age i u ⊗ᵈ (⊤ : Y.DCut)) := by
  let f (k) (i) := (q k).cut (age i) (v i) z
  simp_rw [Tile.cut_pi age v z]
  change gap (s.sup ((piTens X Y).dmapIso ∘ fun k => DCut.pi (f k))) _ = _
  rw [← map_finset_sup,
    ← DCut.pi_finset_sup s f, Iso.dmapIso_apply, DCut.pi_tens,
    Hom.gap_dmap, Iso.dcomap_dmap, DCut.gap_pi]

variable {age v z}

theorem Bound.pi {B : Box} {a C : ℝ}
    (h : ∀ i, Bound B a C (age i) (v i) z) :
    Bound B a C (fun t => DCut.pi fun i => age i t)
      (fun g d => DCut.pi fun i => v i g d) z := by
  intro t u hu _ s q hq
  rw [gap_pi age v z, vol_pi, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h i t hu s q hq

end Diagonal

namespace BDiag
variable {A : AC} {pr : Set Nat.Primes} (X : α → RDiag A pr)

theorem pi_slotCut [Finite α] (B : Box) (w : ℝ) (C : Box) :
    (pi X).slotCut B w C = DCut.pi (fun i => (X i).slotCut B w C) := by
  by_cases h : C ≤ B
  · simp only [slotCut, dite_eq_left h]
    exact congrArg toDual (Cut.piMap_ker fun i => ((X i).res h w).fiber)
  · simp only [slotCut, dite_eq_right h]
    exact DCut.pi_bot.symm

theorem pi_ageCut [Finite α] (B : Box) (w t : ℝ) :
    ageCut B ((pi X).slotCut B w) t =
      DCut.pi fun i => ageCut B ((X i).slotCut B w) t := by
  by_cases h : 0 < t
  · simp only [ageCut, dite_eq_left h]; exact pi_slotCut ..
  · simp only [ageCut, dite_eq_right h]; exact DCut.pi_bot.symm

theorem pi_rho [Fintype α] : (pi X).rho = ∑ i, (X i).rho :=
  Bundle.rank_pi (fun i => (X i).tape 1)

theorem DegreeBound.pi [Fintype α] {X : α → RDiag A pr} {K : ℝ}
    (h : ∀ i, (X i).DegreeBound K) : (BDiag.pi X).DegreeBound K := by
  intro B w
  rw [pi_rho, Finset.sum_mul]
  exact (Bundle.mass_pi (fun i => (X i).slot B w)).le.trans
    (Finset.sum_le_sum fun i _ => h i B w)

end BDiag

namespace PacketSys
variable [RFClosed] [SlotAPI] {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]

theorem Valid.pi [Fintype α] {X : α → PacketSys S E ι}
    {m : PktMode} {c : α → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ i, (X i).Valid m (c i) K) :
    (PacketSys.pi X).Valid m (∑ i, c i) K where
  toBase := Base.pi (fun i => (h i).toBase)
  nonneg := hK
  degree A := .pi (fun i => (h i).degree A)
  grid hv B := PacketGrid.pi (fun i _ _ _ => (h i).good ..) (fun i => (h i).grid hv B)
  diagonal {A} hA {v} hv B w C hC := by
    rw [show ageCut B (((PacketSys.pi X).R A).slotCut B w) = _
      from funext (BDiag.pi_ageCut (fun i => (X i).R A) B w)]
    exact Diagonal.Bound.pi (fun i => (h i).diagonal hA hv B w C hC)

end PacketSys

end OAI.NumberTheory.BSD
