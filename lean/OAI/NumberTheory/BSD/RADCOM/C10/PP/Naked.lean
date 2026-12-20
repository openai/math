module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.JointCuts
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.PinProducts
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.PP
open Sheet Ob Arr Cut

variable {s : Kit} {I J : Type} [Fintype I] [Fintype J]
  {P : Pins I} {Y Z : s.N.Ob}

attribute [local wt] Desk.core_le

/-! ## Bounds and equivariance -/

/-- A cut-valued function on contexts is well-behaved if bounded
by core times exterior and equivariant. -/
structure Well (s : Kit) {I : Type} [Finite I] {P : Pins I}
    (Y : s.N.Ob) (u : Ctx P → s.N.Cut) : Prop where
  bound (c) : u c ≤ c.core s * Y.full
  equivariant {c d : Ctx P} (e : c.Iso d) :
    u d = (e.toIso.retag s * Y.id).map (u c)

namespace Well

variable {u v : Ctx P → s.N.Cut}

theorem bound_full (h : Well s Y u) (c : Ctx P) :
    u c ≤ (c.board s * Y).full :=
  (h.bound c).trans (mul_le_full (c.core_le s) le_rfl)

theorem inf [s.PlugLaw] (hu : Well s Y u) (hv : Well s Y v) :
    Well s Y (u ⊓ v) where
  bound c := inf_le_left.trans (hu.bound c)
  equivariant e := by
    rwₒ [Pi.inf_apply, Pi.inf_apply, hu.equivariant e, hv.equivariant e, Mono.map_inf]

theorem sup (hu : Well s Y u) (hv : Well s Y v) :
    Well s Y (u ⊔ v) where
  bound c := sup_le (hu.bound c) (hv.bound c)
  equivariant e := by
    rw [Pi.sup_apply, Pi.sup_apply, hu.equivariant e, hv.equivariant e, Arr.map_sup]

theorem amp [s.PlugLaw] (hu : Well s Y u) (Z : s.N.Ob) :
    Well s (Y * Z) (fun c => u c * Z.full) where
  bound c := by
    rw [full_mul, ← mul_assoc]
    exact mul_le_mul' (hu.bound c) le_rfl
  equivariant {c _} e := by
    have := hu.bound_full c
    rwₒ [hu.equivariant e, id_mul, ← mul_assoc, map_mul_id]

theorem map [s.PlugLaw] (hu : Well s Y u) {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) :
    Well s Z (fun c => ((c.board s).id * f).map (u c)) where
  bound c := by
    apply le_trans (map_mono _ (hu.bound c))
    rwₒ [map_id_mul]
    exact mul_le_mul' le_rfl (by wt)
  equivariant e := by
    rwₒ [hu.equivariant e, ← map_comp, ← map_comp, ← comp_mul_comp, ← comp_mul_comp,
      id_comp, comp_id, comp_id, id_comp]

theorem atom (P : Pins I) (s : Kit) [s.AtomLaw] {B : Atom I} (hb : B.Clean) :
    Well s (s.panel B) (fun c : Ctx P => c.sectionCut s c.incl.anc B) where
  bound _ := Desk.sectionCut_le s _ (hb.sep _)
  equivariant e := Desk.sectionCut_iso_desk s e.toIso
    (congrArg PinEmb.anc e.comm) (hb.sep _) (hb.sep _)

end Well

namespace Form

variable {u v : Ctx (Pins.empty I) → s.N.Cut}

theorem cast (hu : Form s Y u) (e : Y = Z) : Form s Z u := e ▸ hu

theorem congr (hu : Form s Y u) (e : ∀ c, u c = v c) : Form s Y v :=
  (funext e : u = v) ▸ hu

variable [s.AtomLaw]

variable (s) in
theorem sectionCut {B : Atom I} (hb : B.Clean) :
    Form s (s.panel B) (fun c : Ctx (Pins.empty I) => c.sectionCut s c.incl.anc B) :=
  .atom B hb (fun _ _ j => j.sectionCut_eq s)

/-- Induction on syntax, with atom case the canonical joint cut. -/
theorem induction
    {motive : (Y : s.N.Ob) → (u : Ctx (Pins.empty I) → s.N.Cut) → Form s Y u → Prop}
    (sectionCut : ∀ (B : Atom I) (hb : B.Clean), motive _ _ (.sectionCut s hb))
    (inf : ∀ {Y u v} (h : Form s Y u) (k : Form s Y v),
      motive _ _ h → motive _ _ k → motive _ _ (h.inf k))
    (sup : ∀ {Y u v} (h : Form s Y u) (k : Form s Y v),
      motive _ _ h → motive _ _ k → motive _ _ (h.sup k))
    (amp : ∀ {Y u} (Z : s.N.Ob) (h : Form s Y u),
      motive _ _ h → motive _ _ (h.amp Z))
    (map : ∀ {Y Z u} {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) (h : Form s Y u),
      motive _ _ h → motive _ _ (h.map hf))
    {Y u} (hu : Form s Y u) : motive _ _ hu := by
  induction hu with
  | @atom B hb u e =>
    have : u = _ := funext fun c => e c _ (c.joint _ _ (hb.sep _))
    subst u
    exact sectionCut B hb
  | inf h k ihu ihv => exact inf h k ihu ihv
  | sup h k ihu ihv => exact sup h k ihu ihv
  | amp h Z ih => exact amp Z h ih
  | map h hf ih => exact map hf h ih

theorem well (hu : Form s Y u) : Well s Y u := by
  induction hu using Form.induction with
  | sectionCut B hb => exact .atom _ s hb
  | inf _ _ ihu ihv => exact ihu.inf ihv
  | sup _ _ ihu ihv => exact ihu.sup ihv
  | amp Z _ ih => exact ih.amp Z
  | map hf _ ih => exact ih.map hf

/-! ## Spectators and adding pins -/

variable {c d : Ctx (Pins.empty I)}

/-- Product law for naked formulas. -/
theorem product (hu : Form s Y u)
    {a : Desk} (k : Desk.Sum a c.toDesk d.toDesk)
    (h : c.incl.anc.trans k.right.anc = d.incl.anc) :
    u d = a.core s * u c := by
  induction hu using Form.induction with
  | sectionCut B hb => exact Desk.sectionCut_product s k h (hb.sep _)
  | inf hu hv ihu ihv =>
    rw [Pi.inf_apply, Pi.inf_apply, ihu, ihv,
      mul_inf_cut (a.core_le s) (hu.well.bound_full c) (hv.well.bound_full c)]
  | sup _ _ ihu ihv =>
    rw [Pi.sup_apply, Pi.sup_apply, ihu, ihv, mul_sup_cut]
  | amp _ _ ih => beta_reduce; rw [ih, mul_assoc]
  | map _ hu ih =>
    have := hu.well.bound_full c
    beta_reduce
    rwₒ [ih, k.board s, id_mul, mul_assoc, map_id_mul]

/-- Adding pins on arbitrary anchors: inclusion with new plate on the left. -/
theorem adds_le (hu : Form s Y u)
    {R : Pins J} {α : R.J ↪ ℕ} {f : J ↪ c.I}
    (k : c.toDesk.Adds d.toDesk f R α)
    (h : c.incl.anc.trans k.anc = d.incl.anc) :
    u d ≤ (s.plate R (pinTint α)).full * u c := by
  induction hu using Form.induction with
  | sectionCut B hb => exact Desk.sectionCut_add_le s k h (hb.sep _)
  | inf hu hv ihu ihv =>
    rw [Pi.inf_apply, Pi.inf_apply,
      mul_inf_cut le_rfl (hu.well.bound_full c) (hv.well.bound_full c)]
    exact inf_le_inf ihu ihv
  | sup _ _ ihu ihv =>
    rw [Pi.sup_apply, Pi.sup_apply, mul_sup_cut]
    exact sup_le_sup ihu ihv
  | amp _ _ ih =>
    rw [← mul_assoc]
    exact mul_le_mul' ih le_rfl
  | map _ hu ih =>
    refine le_trans (map_mono _ ih) ?_
    have := hu.well.bound_full c
    rwₒ [k.board s, (k.apart s).eq, id_mul, mul_assoc, map_id_mul]

/-! ## More formulas -/

variable (s I) in
theorem core : Form s 1 (fun c : Ctx (Pins.empty I) => c.core s) := by
  let B : Atom I := (Pins.empty I).atom (show Empty ↪ _ from .ofIsEmpty)
  have hb : B.Clean := fun i => Empty.elim i
  have : IsEmpty B.spr.J := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty B.K := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (Pins.empty I).J := inferInstanceAs (IsEmpty Empty)
  have hp : s.panel B = 1 := (s.panel_pins ..).trans (s.plate_empty ..)
  exact ((sectionCut s hb).cast hp).congr fun c => c.sectionCut_empty s _ B

variable (I) in
theorem top (Y : s.N.Ob) :
    Form s Y (fun c : Ctx (Pins.empty I) => c.core s * Y.full) :=
  ((core s I).amp Y).cast (one_mul Y)

variable (I) in
theorem external {a : s.N.Cut} (h : a ≤ Y.full) :
    Form s Y (fun c : Ctx (Pins.empty I) => c.core s * a) := by
  let f := Reg.incl Y a h
  have hf : f :ₒ f.src ⟶ Y := ⟨rfl, Reg.incl_tgt ..⟩
  have hi : f.map f.src.full = a := Reg.incl_im ..
  refine ((top I f.src).map hf).congr fun c => ?_
  rw [map_id_mul (c.core_le s) le_rfl, hi]

variable (s) in
/-- Even a non-clean atom is given by a formula wherever its colors are available. -/
theorem exists_sectionCut (B : Atom I) :
    ∃ u, Form s (s.panel B) u ∧
      ∀ c : Ctx (Pins.empty I), Sep (pinTint c.paint) B.tint →
        u c = c.sectionCut s c.incl.anc B := by
  let t : B.spr.J ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  let A := B.recolor (t.trans ⟨Sum.inr, Sum.inr_injective⟩) B.ink
  have ha : A.Clean := fun _ _ => Sum.inr_ne_inl
  let r := AtomEmb.refl B
  let e : AtomEmb (.refl I) A B := ⟨r.spr, r.ind, r.cols, r.verts, r.edges⟩
  have he : e.Full := ⟨Function.surjective_id, Function.surjective_id⟩
  have hm : s.panelMap e :ₒ s.panel A ⟶ s.panel B := s.panelMap_on e
  exact ⟨_, (sectionCut s ha).map hm,
    fun c hs => (c.sectionCut_panelMap s _ he (ha.sep _) hs).symm⟩

/-- A naked formula read on a larger anchor display. -/
theorem lift (hu : Form s Y u) (e : PinEmb (Pins.empty I) (Pins.empty J)) :
    Form s Y (fun c => u (c.restrict e)) := by
  induction hu using Form.induction with
  | sectionCut B hb =>
    exact ((sectionCut s (hb.map e.anc)).cast (s.panel_map B _)).congr
      fun c => c.sectionCut_map s _ _ (hb.sep _)
  | inf _ _ ihu ihv => exact ihu.inf ihv
  | sup _ _ ihu ihv => exact ihu.sup ihv
  | amp Z _ ih => exact ih.amp Z
  | map hf _ ih => exact ih.map hf

/-- Compilation: reading a formula after adding pins on display
is itself given by a formula, with the plate as extra exterior factor. -/
theorem compile (hu : Form s Y u) (R : Pins I) (α : R.J ↪ ℕ) :
    ∃ v, Form s (s.plate R (pinTint α) * Y) v ∧
      ∀ (c d : Ctx (Pins.empty I)) (k : c.toDesk.Adds d.toDesk c.incl.anc R α),
        c.incl.anc.trans k.anc = d.incl.anc → v c = u d := by
  induction hu using Form.induction with
  | sectionCut B hb =>
    obtain ⟨v, hv, ev⟩ := exists_sectionCut s (B.withPins R (pinTint α))
    refine ⟨v, hv.cast (s.panel_withPins B R _ (fun _ _ => Ne.symm (hb _ _))), ?_⟩
    intro c d k h
    exact (ev c (k.sep_withPins (hb.sep _))).trans
      (k.sectionCut_withPins s h (hb.sep _))
  | inf _ _ ihu ihv =>
    obtain ⟨v, hv, ev⟩ := ihu
    obtain ⟨w, hw, ew⟩ := ihv
    exact ⟨_, hv.inf hw, fun c d k h => by
      rw [Pi.inf_apply, Pi.inf_apply, ev c d k h, ew c d k h]⟩
  | sup _ _ ihu ihv =>
    obtain ⟨v, hv, ev⟩ := ihu
    obtain ⟨w, hw, ew⟩ := ihv
    exact ⟨_, hv.sup hw, fun c d k h => by
      rw [Pi.sup_apply, Pi.sup_apply, ev c d k h, ew c d k h]⟩
  | amp Z _ ih =>
    obtain ⟨v, hv, ev⟩ := ih
    exact ⟨_, (hv.amp Z).cast (mul_assoc ..), fun c d k h =>
      congrArg (· * Z.full) (ev c d k h)⟩
  | @map Y Z _ f hf _ ih =>
    obtain ⟨v, hv, ev⟩ := ih
    let T := s.plate R (pinTint α)
    have htf : T.id * f :ₒ T * Y ⟶ T * Z := by wt
    refine ⟨_, hv.map htf, fun c d k h => ?_⟩
    beta_reduce
    rw [ev c d k h, k.board s, id_mul, mul_assoc]

end Form
end OAI.NumberTheory.BSD.RADCOM.C10.PP
