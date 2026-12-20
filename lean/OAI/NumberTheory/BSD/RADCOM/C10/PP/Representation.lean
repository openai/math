module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Naked
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Erase
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.PinProducts
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.PP
open Sheet Ob Arr Cut

variable {s : Kit} {I J : Type} [Fintype I] [Fintype J]
  {P : Pins I} {Q : Pins J} {Y Z : s.N.Ob} {u v : Ctx P → s.N.Cut}

namespace Represented

theorem well (hu : Represented s Y u) : Well s Y u :=
  ⟨hu.bound, hu.equivariant⟩

theorem of_well (hu : Well s Y u)
    (hr : ∀ α : P.J ↪ ℕ, ∃ v, Form s (s.plate P (pinTint α) * Y) v ∧
      ∀ c d, (PinSplit.all P).Pair α c d → v c = u d) :
    Represented s Y u :=
  ⟨hu.bound, hu.equivariant, hr⟩

theorem congr (hu : Represented s Y u) (e : ∀ c, u c = v c) :
    Represented s Y v :=
  (funext e : u = v) ▸ hu

/-! ## Products and addition -/

section
variable [s.AtomLaw]

theorem product (hu : Represented s Y u) {c d : Ctx P}
    {a : Desk} (k : Desk.Sum a c.toDesk d.toDesk)
    (h : c.incl.trans k.right.toPinEmb = d.incl) :
    u d = a.core s * u c := by
  obtain ⟨l, hl⟩ := k.erase h
  obtain ⟨v, hv, ev⟩ := hu.formula d.colors
  rw [← ev _ _ (d.pairRaw rfl), ← ev _ _ (c.pairRaw (k.right.colors_eq h))]
  exact hv.product l hl

theorem adds_le (hu : Represented s Y u) {c d : Ctx P}
    {α : Q.J ↪ ℕ} {f : J ↪ c.I}
    (k : c.toDesk.Adds d.toDesk f Q α)
    (h : c.incl.trans k.toPinEmb = d.incl) :
    u d ≤ (s.plate Q (pinTint α)).full * u c := by
  obtain ⟨l, hl⟩ := k.erase h
  obtain ⟨v, hv, ev⟩ := hu.formula d.colors
  rw [← ev _ _ (d.pairRaw rfl), ← ev _ _ (c.pairRaw (k.colors_eq h))]
  exact hv.adds_le l hl

/-! ## Basic closure -/

variable (P) in
/-- A naked formula evaluated on contexts of P (forgetting pin display). -/
theorem of_form {w : Ctx (Pins.empty I) → s.N.Cut} (hw : Form s Y w) :
    Represented s Y (fun c => w (c.restrict (PinSplit.all P).left)) where
  bound c := hw.well.bound (c.restrict _)
  equivariant e := hw.well.equivariant (e.restrict _)
  formula α := by
    obtain ⟨v, hv, ev⟩ := hw.compile P α
    exact ⟨v, hv, fun c d j => ev c (d.restrict _) j.adds j.incl_anc⟩

variable (s P) in
theorem atom {B : Atom I} (hb : B.Clean) :
    Represented s (s.panel B) (fun c : Ctx P => c.sectionCut s c.incl.anc B) :=
  of_form P (.sectionCut s hb)

variable (P) in
theorem external {a : s.N.Cut} (h : a ≤ Y.full) :
    Represented s Y (fun c : Ctx P => c.core s * a) :=
  of_form P (.external I h)

/-- Lifting along an embedding of displays. Add the complementary
pins first; then read the old formula before its installation. -/
theorem lift (hu : Represented s Y u) (e : PinEmb P Q) :
    Represented s Y (fun c => u (c.restrict e)) where
  bound c := hu.bound (c.restrict e)
  equivariant i := hu.equivariant (i.restrict e)
  formula γ := by
    obtain ⟨R, b, ha, hs⟩ := e.exists_complement
    obtain ⟨v, hv, ev⟩ := hu.formula (e.pin.trans γ)
    obtain ⟨w, hw, ew⟩ := (hv.lift (.emptyIn _ e.anc)).compile R (b.pin.trans γ)
    refine ⟨w, hw.cast ?_, fun c d j => ?_⟩
    · rw [s.plate_split (pinTint γ) b e hs.symm, mul_assoc]
      rfl
    · obtain ⟨m, k, hk, ⟨j'⟩⟩ := j.factor e b ha hs
      exact (ew c m k hk).trans (ev _ _ j')

end

theorem inf [s.PlugLaw] (hu : Represented s Y u) (hv : Represented s Y v) :
    Represented s Y (u ⊓ v) := by
  refine of_well (hu.well.inf hv.well) fun α => ?_
  obtain ⟨x, hx, ex⟩ := hu.formula α
  obtain ⟨y, hy, ey⟩ := hv.formula α
  exact ⟨_, hx.inf hy, fun c d j => by
    rw [Pi.inf_apply, Pi.inf_apply, ex c d j, ey c d j]⟩

theorem sup (hu : Represented s Y u) (hv : Represented s Y v) :
    Represented s Y (u ⊔ v) := by
  refine of_well (hu.well.sup hv.well) fun α => ?_
  obtain ⟨x, hx, ex⟩ := hu.formula α
  obtain ⟨y, hy, ey⟩ := hv.formula α
  exact ⟨_, hx.sup hy, fun c d j => by
    rw [Pi.sup_apply, Pi.sup_apply, ex c d j, ey c d j]⟩

theorem amp [s.PlugLaw] (hu : Represented s Y u) (Z : s.N.Ob) :
    Represented s (Y * Z) (fun c => u c * Z.full) := by
  refine of_well (hu.well.amp Z) fun α => ?_
  obtain ⟨x, hx, ex⟩ := hu.formula α
  exact ⟨_, (hx.amp Z).cast (mul_assoc ..), fun c d j => congrArg (· * Z.full) (ex c d j)⟩

theorem map [s.PlugLaw] (hu : Represented s Y u) {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) :
    Represented s Z (fun c => ((c.board s).id * f).map (u c)) := by
  refine of_well (hu.well.map hf) fun α => ?_
  obtain ⟨x, hx, ex⟩ := hu.formula α
  let T := s.plate P (pinTint α)
  have ht : T.id * f :ₒ T * Y ⟶ T * Z := by wt
  refine ⟨_, hx.map ht, fun c d j => ?_⟩
  rw [ex c d j, j.board s, id_mul, mul_assoc]

/-! ## Preimages by graph -/

variable [s.AtomLaw]
attribute [local wt] Desk.core_le

/-- Relative preimage under a split epi: image under section plus kernel. -/
private theorem comap_split (hu : Represented s Y u)
    {f g : s.N.Arr} (hf : f :ₒ Z ⟶ Y) (hg : g :ₒ Y ⟶ Z)
    (h : f ⊚ g = Y.id) :
    Represented s Z (fun c =>
      c.core s * Z.full ⊓ ((c.board s).id * f).comap (u c)) := by
  have hk : f.ker ≤ Z.full := by wt
  refine ((external P hk).sup (hu.map hg)).congr fun c => ?_
  rw [Pi.sup_apply]
  let i := (c.board s).id
  have hpre : (i * f).map ((i * g).map (u c)) = u c := by
    unfold i
    rwₒ [← map_comp, ← comp_mul_comp, h, id_comp, ← id_mul, map_id,
      inf_eq_left.mpr (hu.well.bound_full c)]
  have hp : (i * f).comap (u c) = (i * f).ker ⊔ (i * g).map (u c) := by
    have hm : (i * g).map (u c) ≤ (i * f).src.full := by unfold i; wt
    exact (congrArg _ hpre.symm).trans (by rw [comap_map, inf_eq_left.mpr hm])
  rw [hp, ← inf_sup_assoc_of_le _ ((hu.map hg).bound c), Arr.ker,
    mul_comap_cut (c.core_le s) bot_le, mul_bot_cut, hf.src]
  rfl

/-- Relative preimage under any exterior arrow. -/
theorem comap (hu : Represented s Y u) {f : s.N.Arr} (hf : f :ₒ Z ⟶ Y) :
    Represented s Z (fun c =>
      c.core s * Z.full ⊓ ((c.board s).id * f).comap (u c)) := by
  have ha : Z.id.pair f :ₒ Z ⟶ Z ⊞ Y := by wt
  have hp : Z.fst Y :ₒ Z ⊞ Y ⟶ Z := by wt
  have hq : Z.snd Y :ₒ Z ⊞ Y ⟶ Y := by wt
  have hr : Z.inr Y :ₒ Y ⟶ Z ⊞ Y := by wt
  have h₁ := (external P le_rfl).map ha
  have h₂ := comap_split hu hq hr (snd_inr ..)
  refine ((h₁.inf h₂).map hp).congr fun c => ?_
  rwₒ [Pi.inf_apply, ← inf_assoc, inf_eq_left.mpr (h₁.bound c),
    ← map_inf_comap, ← comap_comp, ← map_comp,
    ← comp_mul_comp, ← comp_mul_comp, fst_comp_pair, snd_comp_pair,
    id_comp, ← id_mul, map_id, inf_eq_left]
  exact inf_le_left.trans (mul_le_full (c.core_le s) le_rfl)

/-- Every generated term is represented. -/
theorem of_generated (hu : Generated s P Y u) : Represented s Y u := by
  induction hu with
  | represented h => exact h
  | external h => exact external _ h
  | inf _ _ ihu ihv => exact ihu.inf ihv
  | sup _ _ ihu ihv => exact ihu.sup ihv
  | amp _ Z ih => exact ih.amp Z
  | map _ hf ih => exact ih.map hf
  | comap _ hf ih => exact ih.comap hf
  | lift _ e ih => exact ih.lift e

theorem of_term (U : Term s P Y) : Represented s Y U.eval :=
  of_generated U.generated

end Represented

/-! ## Packing -/

variable [s.AtomLaw]
attribute [local wt] Desk.core_le

variable (s) in
theorem retag_map_bound {a b : Desk} (e : a.Iso b) (Y : s.N.Ob) :
    (e.retag s * Y.id).map (a.core s * Y.full) = b.core s * Y.full := by
  rwₒ [map_mul_id, e.map_core s]

namespace Form

variable {α : P.J ↪ ℕ} {w : Ctx (Pins.empty I) → s.N.Cut}
    (hw : Form s (s.plate P (pinTint α) * Y) w)

/-- Evaluate w after uninstalling, retag plate to actual colors,
then clamp. -/
private def run (_hw : Form s (s.plate P (pinTint α) * Y) w)
    (β : P.J ↪ ℕ) (c : Ctx (Pins.empty I)) (d : Ctx P) : s.N.Cut :=
  ((c.board s).id * (s.plateRetag P (pinTint α) (pinTint β) * Y.id)).map (w c) ⊓
    (d.core s * Y.full)

private theorem run_iso
    {β β' : P.J ↪ ℕ} {c c' : Ctx (Pins.empty I)} {d d' : Ctx P}
    (j : (PinSplit.all P).Pair β c d)
    (j' : (PinSplit.all P).Pair β' c' d')
    (g : d.Iso d') :
    hw.run β' c' d' = (g.retag s * Y.id).map (hw.run β c d) := by
  obtain ⟨e,h⟩ := j.exists_iso_left j' g
  unfold run
  rwₒ [hw.well.equivariant e, Mono.map_inf, retag_map_bound,
    j.retag s j' e g h, mul_assoc, ← map_comp, ← map_comp,
    ← comp_mul_comp, id_comp, comp_id,
    ← comp_mul_comp, ← comp_mul_comp, Kit.plateRetag_comp, comp_id, comp_id]

include hw in
/-- Packing lemma. -/
theorem pack : ∃ U : Term s P Y, ∀ c d, (PinSplit.all P).Pair α c d →
    U.eval d = w c ⊓ (d.core s * Y.full) := by
  let u (d : Ctx P) := hw.run d.colors d.raw d
  have hu : Well s Y u :=
    ⟨fun _ => inf_le_right,
      fun {d d'} g => hw.run_iso (d.pairRaw rfl) (d'.pairRaw rfl) g⟩
  have ev {β c d} (j : (PinSplit.all P).Pair β c d) :
      hw.run β c d = u d := by
    convert hw.run_iso (d.pairRaw rfl) j (.refl d) using 1
    change u d = Arr.map _ (u d)
    rw [Ctx.Iso.refl_toIso, Desk.Iso.retag_refl, ← id_mul, map_id,
      inf_eq_left.mpr (hu.bound_full d)]
  have hr : Represented s Y u := by
    refine .of_well hu fun β => ?_
    have ht : s.plateRetag P (pinTint α) (pinTint β) * Y.id :ₒ
        s.plate P (pinTint α) * Y ⟶ s.plate P (pinTint β) * Y := by wt
    obtain ⟨v, hv, hv'⟩ := (Represented.external P (le_refl Y.full)).formula β
    refine ⟨_, (hw.map ht).inf hv, fun c d j => ?_⟩
    rw [Pi.inf_apply, hv' c d j]
    exact ev j
  refine ⟨⟨u, .represented hr⟩, fun c d j => ?_⟩
  change u d = _
  rw [← ev j, run, Kit.plateRetag_self, ← id_mul, ← id_mul, map_id,
    inf_eq_left.mpr (hw.well.bound_full c)]

end Form

/-! ## Promotion and demotion -/

section

variable {R L : Pins I} {t : PinSplit P R L} {α : R.J ↪ ℕ} {γ : L.J ↪ ℕ}
    (hγ : t.right.pin.trans γ = α)
    {c : Ctx P} {d : Ctx L} (j : t.Pair α c d)

include hγ

variable (s) in
private theorem plates (Y : s.N.Ob) :
    s.plate L (pinTint γ) * Y =
    s.plate P (pinTint (t.left.pin.trans γ)) * (s.plate R (pinTint α) * Y) := by
  rw [s.plate_split _ t.left t.right t.pin, ← hγ, mul_assoc]
  rfl

include j in
/-- Recolor an installation pair. The same retag transports evaluations
before and after installation. -/
private theorem recolor (U : Term s P (s.plate R (pinTint α) * Y)) :
    ∃ (c' : Ctx P) (d' : Ctx L) (g : d'.Iso d), Nonempty (t.Pair α c' d') ∧
      d'.colors = γ ∧
      U.eval c = (g.retag s * Y.id).map (U.eval c') := by
  obtain ⟨d', ⟨i⟩, hc⟩ := d.exists_iso_colors γ
  have ha : t.right.pin.trans d'.colors = α := by rw [hc, hγ]
  obtain ⟨c', ⟨j'⟩⟩ := t.exists_pair_left ha
  obtain ⟨e,h⟩ := j'.exists_iso_left j i.symm
  refine ⟨c', d', i.symm, ⟨j'⟩, hc, ?_⟩
  rw [j'.retag s j e i.symm h, Kit.plateRetag_self, mul_assoc, ← id_mul]
  exact (Represented.of_term U).equivariant e

omit hγ

private theorem exists_promote (t : PinSplit P R L) (α : R.J ↪ ℕ)
    (U : Term s P (s.plate R (pinTint α) * Y)) :
    ∃ V : Term s L Y, ∀ c d, t.Pair α c d →
      V.eval d = U.eval c ⊓ (d.core s * Y.full) := by
  obtain ⟨γ, hγ, _⟩ := extend_fresh t.right.pin α Set.finite_empty
  obtain ⟨v, hv, ev⟩ := (Represented.of_term U).formula (t.left.pin.trans γ)
  obtain ⟨V, hV⟩ := (hv.cast (plates s (t := t) hγ Y).symm).pack
  refine ⟨V, fun c d j => ?_⟩
  obtain ⟨c', d', g, ⟨j'⟩, hc, hU⟩ := recolor hγ j U
  have hc' : c'.colors = t.left.pin.trans γ := by rw [j'.colors_left, hc]
  let k := c'.pairRaw hc'
  rwₒ [(Represented.of_term V).equivariant g,
    hV _ _ (j'.afterAll k hc), ev _ _ k, Mono.map_inf, retag_map_bound, hU]

private theorem exists_demote (t : PinSplit P R L) (α : R.J ↪ ℕ)
    (V : Term s L Y) :
    ∃ U : Term s P (s.plate R (pinTint α) * Y), ∀ c d, t.Pair α c d →
      U.eval c = V.eval d := by
  obtain ⟨γ, hγ, _⟩ := extend_fresh t.right.pin α Set.finite_empty
  obtain ⟨v, hv, ev⟩ := (Represented.of_term V).formula γ
  obtain ⟨U, hU⟩ := (hv.cast (plates s (t := t) hγ Y)).pack
  refine ⟨U, fun c d j => ?_⟩
  obtain ⟨c', d', g, ⟨j'⟩, hc, hu⟩ := recolor hγ j U
  have hc' : c'.colors = t.left.pin.trans γ := by rw [j'.colors_left, hc]
  let k := c'.pairRaw hc'
  have hb : V.eval d' ≤ c'.core s * (s.plate R (pinTint α) * Y).full := by
    rw [full_mul, ← mul_assoc]
    exact (V.eval_le d').trans (mul_le_mul' (j'.adds.core_le s) le_rfl)
  rw [hu, (Represented.of_term V).equivariant g, hU _ _ k,
    ev _ _ (j'.afterAll k hc), inf_eq_left.mpr hb]

end

variable (s) in
/-- The non-rank PP laws follow from the atom laws. -/
theorem law : s.PPLaw where
  laws _ _ := {
    represented U := Represented.of_term U
    atom {P _ B} hb {_} j := by
      have h : ∃ U : Term s P (s.panel B), ∀ c A, c.toDesk.Joint c.incl.anc B A →
          U.eval c = s.atom c.shade A :=
        ⟨⟨_, .represented (Represented.atom s P hb)⟩, fun _ _ k => k.sectionCut_eq s⟩
      exact Classical.epsilon_spec h _ _ j
    promote j _ U := Classical.epsilon_spec (exists_promote _ _ U) _ _ j
    demote j _ V := Classical.epsilon_spec (exists_demote _ _ V) _ _ j
    install {_ _ _ t _ c d} j {_} U :=
      (Represented.of_term U).adds_le (c := c) (d := d.restrict t.left) j.adds j.comm
    product k h _ U := (Represented.of_term U).product k h
  }

end OAI.NumberTheory.BSD.RADCOM.C10.PP
