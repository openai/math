module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TransLift
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Anchors
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Rigidity
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Twist
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Agreement
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.IsoFib

/-!
# Factorization through a trim

Given F:W→V trim and H:Z→V strong, lift Z anchors to W and use generic
cut lifting on visible to produce a deep comparison Z→W. Apply comparison
theory and rigidity, then strictify the resulting factorization square.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

open Sheet Ob Arr OAI.NumberTheory.BSD.RADCOM.Log
variable {I : Type 1} {Z W V : Coh}

theorem spans [Z.Strict] [Z.Trimmed] {A : Z.Anchors I} (a : A.Covers) (Y : Z.G.Ob) :
    ∃ x K j p, (j :ₒ K ⟶ A.host x) ∧ j.Mono ∧ (p :ₒ K ⟶ Y) ∧ p.Epi := by
  obtain ⟨B, L, U, f, b, u, hf, i⟩ := Trimmed.interval Y
  obtain ⟨x, g, hg, k⟩ := a b.bundle
  refine ⟨x, (Z.η.ob B).sub U, Z.η.arr g.inv ⊚ (Z.η.ob B).incl U,
    f ⊚ (Z.η.ob B).cls L U, ?_, ?_, ?_, ?_⟩ <;> wt

variable [Z.Core] [W.Core] [V.Core] [Z.Trimmed] [W.Trimmed] [Z.Dense] [W.Dense]
variable (F : Strong W V) [F.Trim] (H : Strong Z V)

-- Uniform hypotheses
set_option linter.unusedSectionVars false

/-- Anchors with equal images in V. -/
structure Match (A : Z.Anchors I) (B : W.Anchors I) : Prop where
  same : B.image F.toMap = A.image H.toMap

theorem exists_match (A : Z.Anchors I) : ∃ B, Match F H A B := by
  choose val ok e using fun i => F.liftBundle (H.bundle (A.ok i))
  have v : F.c.ob ∘ val = H.c.ob ∘ A.val := funext e
  refine ⟨⟨val, ok⟩, ⟨?_⟩⟩
  exact (Anchors.mk.injEq ..).mpr v

namespace Match

variable {F H} {A : Z.Anchors I} {B : W.Anchors I} (m : Match F H A B)
  {x y : Expr I} {U : Z.G.Cut}

include m

theorem bun (x) : F.c.ob (B.bun x) = H.c.ob (A.bun x) := by
  rw [← B.image_bun, m.same, A.image_bun]

theorem top (x) : F.g.cut (B.top x) = H.g.cut (A.top x) := by
  rw [← B.image_top, m.same, A.image_top]

theorem arr (f : OAI.NumberTheory.BSD.RADCOM.Log.Hom x y) : F.g.arr (B.arr f) = H.g.arr (A.arr f) := by
  rw [← B.image_arr, m.same, A.image_arr]

omit m in
def cut (_m : Match F H A B) (x : Expr I) (U : Z.G.Cut) : W.G.Cut :=
  F.g.liftCut (B.host x) (H.g.cut U)

theorem le (x U) : m.cut x U ≤ B.top x := by
  unfold cut; wt

theorem eq (u : U ≤ A.top x) : F.g.cut (m.cut x U) = H.g.cut U := by
  apply F.g.cut_liftCut_of_exists
  apply Strong.Trim.liftCut (F := F) (B.bundle x)
  rw [m.bun]
  exact H.visible (Dense.visible ⟨A.bundle x, u⟩)

theorem test (u : U ≤ A.top x) {S} (s : S ≤ B.top x)
    (e : F.g.cut S = H.g.cut U) : m.cut x U = S :=
  (F.g.cut_injT (m.le ..) s).mp ((m.eq u).trans e.symm)

theorem reg (u : Z.Reg (A.bun x) U) :
    W.Reg (B.bun x) (m.cut x U) := by
  have v := H.reg u
  rw [← m.bun] at v
  obtain ⟨_, r, e⟩ := F.liftReg v
  rwa [m.test u.le r.le e]

attribute [local wt] Anchors.src_arr Anchors.tgt_arr le

def comparison : Comparison A B where
  cut := m.cut
  le _ := m.le ..
  top x := m.test le_rfl le_rfl (m.top x)
  bot _ := m.test bot_le bot_le (by rw [Map.cut_bot, Map.cut_bot])
  inf u v := m.test (inf_le_left.trans u) (inf_le_left.trans (m.le ..)) (by
    rwₒ [F.g.cut_infT (m.le ..), m.eq u, m.eq v, H.g.cut_infT u v])
  sup u v := m.test (sup_le u v) (sup_le (m.le ..) (m.le ..)) (by
    rw [Map.cut_sup, m.eq u, m.eq v, Map.cut_sup])
  map f _ u := m.test (A.map_le ..) (B.map_le ..) (by
    rwₒ [Map.cut_map, m.eq u, m.arr, Map.cut_map])
  comap f _ u := m.test (A.comap_le ..) (B.comap_le ..) (by
    rwₒ [Map.cut_comap, m.eq u, m.arr, Map.cut_comap])
  right y u := m.test (A.mul_le u le_rfl) (B.mul_le (m.le ..) le_rfl) (by
    rw [Map.cut_mul, m.eq u, m.top, Map.cut_mul])
  len_cut u := by rw [← F.len_cut (m.le ..), m.eq u, H.len_cut u]
  reg := m.reg
  deg u := by rw [← F.deg (m.reg u), m.bun, m.eq u.le, H.deg u]

theorem deep : m.comparison.Deep := by
  intro x n p t nn u
  change (W.D _).P (p.map (m.cut x)) t = _
  have e : (p.map (m.cut x)).map F.g.cut = p.map H.g.cut :=
    Pens.ext rfl (funext fun i => m.eq (u i))
  rw [← F.P_fin (B.bundle x) _ t nn (fun i => m.le _ (p.tgt i)), e, m.bun,
    H.P_fin (A.bundle x) p t nn u]

open Sheet.Map.Alias

variable {G : Strong Z W}

/-- The comparison on anchors gives a monoidal iso over V. -/
theorem rigid (c : A.Covers) (v : m.comparison.Via G.toMap) :
    ∃ α : (F.g.comp G.g).Trans H.g, α.IsIso ∧ α.Monoidal ∧
      ∀ x, α.app (A.host x) = F.g.arr (W.η.arr (v.iso x)) := by
  apply Test.rigidity_pure (I := PUnit) (F := fun _ => F.g.comp G.g)
    (X := A.host) (e := fun _ x => F.g.arr (W.η.arr (v.iso x))) ⟨⟩
  have src (x) : (W.η.arr (v.iso x)).src = G.g.ob (A.host x) := by
    rw [Map.src_arr, (v.on x).src, G.eta_ob]
  constructor
  · intro x
    apply Filter.Eventually.of_forall
    intro _
    have := v.isIso x
    refine ⟨⟨?_, ?_⟩, by wt⟩
    · rw [Map.comp_ob, Map.src_arr, src]
    · rw [Map.tgt_arr, Map.tgt_arr, (v.on x).tgt, ← F.eta_ob, m.bun, H.eta_ob]
  · intro x U u
    apply Filter.Eventually.of_forall
    intro _
    have : G.g.cut U ≤ (W.η.arr (v.iso x)).src.full := by
      rw [src]; wt
    rwₒ [Map.comp_cut, ← F.g.cut_map, v.cut u]
    exact m.eq u
  · exact ⟨1, A.host_one, Filter.Eventually.of_forall fun _ => by
      rwₒ [v.one, Map.arr_one, Map.arr_one]⟩
  · exact fun x y => ⟨_, A.host_plus .., Filter.Eventually.of_forall fun _ => by
      rwₒ [v.plus, Map.arr_plus, Map.arr_plus]⟩
  · exact fun x y => ⟨_, A.host_mul .., Filter.Eventually.of_forall fun _ => by
      rwₒ [v.mul, Map.arr_mul, Map.arr_mul]⟩
  · exact spans c

theorem factor [ComparisonTheory] [Strictifier] (c : A.Covers) :
    ∃ G : Strong Z W, F.comp G = H := by
  obtain ⟨G, ⟨v⟩⟩ := ComparisonTheory.strong _ c m.deep
  obtain ⟨α, i, n, a⟩ := m.rigid c v
  obtain ⟨g', _, _, _, _, ε, ie, ne, e, app⟩ :=
    α.strictify_square i n (fun _ => Strong.Trim.liftIso (by wt) (by wt))
  obtain ⟨G', o, t⟩ := twist G ε ie ne
  refine ⟨G', strong_ext (fun f => ?_) (fun Y b => ?_)⟩
  · rw [Strong.comp_g_arr, o.arr, ← Map.comp_arr, e]
  · obtain ⟨x, f, hf, k⟩ := c b
    refine ⟨_, _, hf, k, ?_⟩
    rw [Strong.comp_c_ob, ← m.bun]
    have v' := W.isom_eta (G.bundle (A.bundle x)) (v.on x) (v.isIso x)
    have t' := F.isom (t _ (A.bundle x))
    rw [app, a] at t'
    exact t'.tgt_unique (F.isom v')

end Match

variable [ComparisonTheory] [Strictifier]

theorem factor : ∃ G : Strong Z W, F.comp G = H := by
  let A : Z.Anchors {X // Z.Bundle X} := ⟨Subtype.val, Subtype.property⟩
  obtain ⟨_, m⟩ := exists_match F H A
  apply m.factor
  intro X x
  exact ⟨.atom ⟨X, x⟩, X.id, by rw [A.bun_atom]; exact ⟨by rfl, by rfl⟩, by wt⟩

/-- Prescribe generic lift when F there is an equivalence. -/
theorem factor_given [F.g.IsEquiv] (g : Z.G.Map W.G)
    [g.Total] [g.PP] [g.Sym] [g.Strict]
    (e : F.g.comp g = H.g) :
    ∃ G : Strong Z W, F.comp G = H ∧ G.g = g := by
  obtain ⟨G, rfl⟩ := factor F H
  obtain ⟨α, a⟩ : ∃ α : (F.g.comp G.g).Trans (F.g.comp g), α.IsId := by
    rw [e]; exact ⟨_, Map.Trans.isId_refl (F.g.comp G.g)⟩
  obtain ⟨G', o, t⟩ := twist G (α.lift (fun _ _ => by wt))
    (a.isIso.lift _) (a.monoidal_strict.lift _)
  refine ⟨G', strong_ext_bun (fun f => ?_) (fun X b => ?_), Map.ext_total o.arr⟩
  · rw [Strong.comp_g_arr, o.arr, ← Map.comp_arr, e]
  · have i := F.isom (t _ b)
    rwₒ [Map.Trans.arr_lift, a.app, Map.comp_ob, ← G.eta_ob, ← F.eta_ob] at i
    exact i.eq.symm

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
