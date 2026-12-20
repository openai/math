module

public import OAI.NumberTheory.BSD.C14.Register.Frames
public import OAI.NumberTheory.BSD.C14.Register.IsoEmbed

import OAI.NumberTheory.BSD.C05.Flags.Push
import OAI.NumberTheory.BSD.C02.Fence.Range

/-!
# Frame API for cuts and flags

Most statements in `Frames.Generic` also apply directly by dot notation
to `Frames.Frame`. When manipulating frame construction, one can use
`simp only [Frame.toGeneric_tens]` etc. at the beginning to expose
the generic-level construction.
-/

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen


namespace OAI.NumberTheory.BSD.C14.Frames

variable {A : AC} [A.Tensor] {w : Word A} {F : Frames w}
variable {S T : Sites A}

namespace Generic
variable {X Y : A.G.Obj} (f : F.Generic X S)

/-! ### Cuts -/

theorem send_here (U) : F.B.Here S (f.send U) := F.put_here S _

theorem exists_send {z} (hz : F.B.Here S z) : ∃ U, f.send U = z := by
  obtain ⟨V, rfl⟩ := F.put_onto hz
  exact ⟨f.coord.hom.dmap V, by rw [send, f.coord.dcomap_dmap]⟩

theorem send_back {z} (hz : F.B.Here S z) : f.send (f.back z) = z :=
  Function.invFun_eq (f.exists_send hz)

theorem send_embed : Embed X.vol⁻¹ f.send := by
  rw [f.coord.vol_eq, ← mul_one ((w.base S).fiber.vol⁻¹)]
  exact (F.put_embed S).comp f.coord.dcomap_embed

theorem send_injective : Function.Injective f.send :=
  f.send_embed.injective (inv_pos.mpr f.pos)

@[simp] theorem back_send (U) : f.back (f.send U) = U :=
  Function.leftInverse_invFun f.send_injective U

@[simp] theorem send_eq_send {U V} : f.send U = f.send V ↔ U = V :=
  f.send_injective.eq_iff

theorem send_mono : Monotone f.send := f.send_embed.mono

@[simp] theorem send_top : f.send ⊤ = ⊤ := f.send_embed.top

@[simp] theorem send_bot : f.send ⊥ = ⊥ := f.send_embed.toGrade.bot

theorem send_inf (U V) : f.send (U ⊓ V) = f.send U ⊓ f.send V :=
  f.send_embed.inf ..

theorem send_sup (U V) : f.send (U ⊔ V) = f.send U ⊔ f.send V :=
  f.send_embed.sup ..

@[simp] theorem send_le_send {U V} : f.send U ≤ f.send V ↔ U ≤ V := by
  rw [← inf_eq_left, ← f.send_inf, send_eq_send, inf_eq_left]

@[simp] theorem send_eq_bot {U} : f.send U = ⊥ ↔ U = ⊥ := by
  rw [← f.send_bot, send_eq_send]
@[simp] theorem send_eq_top {U} : f.send U = ⊤ ↔ U = ⊤ := by
  rw [← f.send_top, send_eq_send]

@[simp] theorem disjoint_send {U V} :
    Disjoint (f.send U) (f.send V) ↔ Disjoint U V := by
  rw [disjoint_iff, ← f.send_inf, send_eq_bot, ← disjoint_iff]

@[simp] theorem codisjoint_send {U V} :
    Codisjoint (f.send U) (f.send V) ↔ Codisjoint U V := by
  rw [codisjoint_iff, ← f.send_sup, send_eq_top, ← codisjoint_iff]

@[simp] theorem isCompl_send {U V} :
    IsCompl (f.send U) (f.send V) ↔ IsCompl U V := by
  rw [isCompl_iff, disjoint_send, codisjoint_send, ← isCompl_iff]

theorem send_iSup {ι : Sort*} (U : ι → X.DCut) :
    f.send (⨆ i, U i) = ⨆ i, f.send (U i) := by
  obtain ⟨V, h⟩ := f.exists_send (F.B.here_iSup fun i => f.send_here (U i))
  apply le_antisymm
  · rw [← h, send_le_send]
    exact iSup_le fun i => f.send_le_send.mp (by rw [h]; exact le_iSup (fun i => f.send (U i)) i)
  · exact iSup_le fun i => f.send_mono (le_iSup U i)

theorem send_iInf {ι : Sort*} (U : ι → X.DCut) :
    f.send (⨅ i, U i) = ⨅ i, f.send (U i) := by
  obtain ⟨V, h⟩ := f.exists_send (F.B.here_iInf fun i => f.send_here (U i))
  apply le_antisymm
  · exact le_iInf fun i => f.send_mono (iInf_le U i)
  · rw [← h, send_le_send]
    exact le_iInf fun i => f.send_le_send.mp (by rw [h]; exact iInf_le (fun i => f.send (U i)) i)

theorem len_send (U) : len (f.send U) = X.vol⁻¹ * len U :=
  f.send_embed.len_eq _

theorem dist_send (U V) : dist (f.send U) (f.send V) = X.vol⁻¹ * dist U V :=
  f.send_embed.dist_eq ..

theorem gap_send (U V) : gap (f.send U) (f.send V) = X.vol⁻¹ * gap U V :=
  f.send_embed.gap_eq ..

theorem continuous_send : Continuous f.send :=
  f.send_embed.toPush.continuous

/-! ### Coordinates and actions -/

theorem pre_send (e : Y ≅ₒ X) (V) :
    (f.pre e).send V = f.send (e.hom.dcomap V) := by
  unfold send
  congr 1
  exact Hom.comp_dcomap f.coord.hom e.hom _

theorem pre_dmap (e : Y ≅ₒ X) (U) :
    (f.pre e).send (e.hom.dmap U) = f.send U := by
  rw [pre_send, e.dcomap_dmap]

@[simp] theorem cast_self : f.cast rfl = f := by
  ext; rfl

@[simp] theorem cast_send (h : S = T) (U) : (f.cast h).send U = f.send U := by
  subst T; rw [cast_self]

theorem rename_send (r) (U) :
    (f.rename r).send U = F.B.rename r (f.send U) := by
  unfold send
  rw [← F.put_reindex]
  congr 1
  exact Hom.comp_dcomap (w.reindex (S := S) r rfl).hom f.coord.hom _

theorem tens_send (g : F.Generic Y T) (d) (U V) :
    (f.tens g d).send (U ⊗ᵈ V) = f.send U ⊓ g.send V :=
  F.put_pair _ _ d U V

theorem tens_send_left (g : F.Generic Y T) (d) (U) :
    (f.tens g d).send (U ⊗ᵈ ⊤) = f.send U := by
  rw [tens_send, send_top, inf_top_eq]

theorem tens_send_right (g : F.Generic Y T) (d) (V) :
    (f.tens g d).send (⊤ ⊗ᵈ V) = g.send V := by
  rw [tens_send, send_top, top_inf_eq]

theorem pre_iso (g : F.Generic Y S) : g.pre (f.iso g) = f := by
  apply Generic.ext
  change ((f.coord.trans g.coord.symm).trans g.coord) = _
  ext x
  exact g.coord.apply_symm_apply _

theorem send_iso (g : F.Generic Y S) (U) :
    g.send ((f.iso g).hom.dcomap U) = f.send U := by
  rw [← pre_send, pre_iso]

theorem send_iso_dmap (g : F.Generic Y S) (V) :
    f.send ((f.iso g).hom.dmap V) = g.send V :=
  (f.send_iso g _).symm.trans (congrArg _ ((f.iso g).dcomap_dmap V))

/-! ### Flags -/

theorem cut_lift (x) (t : ℝ) : cut (f.lift x) t = f.send (cut x t) :=
  f.send_embed.toPush.cut_pushF ..

theorem lift_on (x) : F.B.On S (f.lift x) :=
  fun t => by rw [cut_lift]; exact f.send_here _

theorem lift_injective : Function.Injective f.lift := by
  intro x y h
  apply cut_ext; intro t
  rw [← f.send_eq_send, ← cut_lift, ← cut_lift, h]

@[simp] theorem lift_eq_lift {x y} : f.lift x = f.lift y ↔ x = y :=
  f.lift_injective.eq_iff

theorem exists_lift {z} (hz : F.B.On S z) : ∃ x, f.lift x = z :=
  (f.send_embed.mem_range_push_iff (X := ShaFiniteness.F X.DCut) z).mpr fun t => f.exists_send (hz t)

theorem lift_unlift {z} (hz : F.B.On S z) : f.lift (f.unlift z) = z :=
  Function.invFun_eq (f.exists_lift hz)

@[simp] theorem unlift_lift (x) : f.unlift (f.lift x) = x :=
  Function.leftInverse_invFun f.lift_injective _

theorem cut_unlift {z} (hz : F.B.On S z) (t) :
    cut (f.unlift z) t = f.back (cut z t) := by
  rw [← f.send_eq_send, f.send_back (hz t), ← cut_lift, f.lift_unlift hz]

theorem lift_mono : Monotone f.lift := f.send_embed.toPush.pushF_mono

@[simp] theorem lift_le_lift {x y} : f.lift x ≤ f.lift y ↔ x ≤ y := by
  simp only [le_iff_cut, cut_lift]
  exact forall_congr' fun _ => f.send_le_send

@[simp] theorem lift_zero : f.lift 0 = 0 := f.send_embed.toPush.pushF_zero

@[simp] theorem lift_anchor (s) : f.lift (anchor s) = anchor s :=
  f.send_embed.toPush.pushF_anchor s

theorem lift_indic (U) : f.lift (indic U) = indic (f.send U) :=
  f.send_embed.toPush.pushF_ind _

theorem lift_shift (x) (s) : f.lift (shift x s) = shift (f.lift x) s :=
  f.send_embed.toPush.pushF_shift ..

theorem lift_dil (s x) : f.lift (dil s x) = dil s (f.lift x) :=
  f.send_embed.toPush.pushF_dil ..

theorem lift_clip (x a b) : f.lift (clip x a b) = clip (f.lift x) a b :=
  f.send_embed.toPush.pushF_clip ..

theorem lift_inf (x y) : f.lift (x ⊓ y) = f.lift x ⊓ f.lift y :=
  f.send_embed.pushF_inf ..

theorem lift_sup (x y) : f.lift (x ⊔ y) = f.lift x ⊔ f.lift y :=
  f.send_embed.pushF_sup ..

theorem lift_chord (x y t) : f.lift (chord x y t) = chord (f.lift x) (f.lift y) t :=
  f.send_embed.pushF_chord ..

theorem lift_cadd (x y) : f.lift (cadd x y) = cadd (f.lift x) (f.lift y) :=
  f.send_embed.pushF_cadd ..

theorem len_lift (x) : len (f.lift x) = X.vol⁻¹ * len x :=
  f.send_embed.toGrade.len_pushF _

theorem pair_lift (x y) : pair (f.lift x) (f.lift y) = X.vol⁻¹ * pair x y :=
  f.send_embed.pair_pushF ..

theorem gap_lift (x y) : gap (f.lift x) (f.lift y) = X.vol⁻¹ * gap x y :=
  f.send_embed.gap_pushF ..

theorem d1_lift (x y) : d1 (f.lift x) (f.lift y) = X.vol⁻¹ * d1 x y := by
  simp only [d1, gap_lift, mul_add]

theorem dist_lift_sq (x y) :
    dist (f.lift x) (f.lift y) ^ 2 = X.vol⁻¹ * dist x y ^ 2 :=
  f.send_embed.dist_pushF_sq ..

theorem size_lift_sq (x) :
    size (f.lift x) ^ 2 = X.vol⁻¹ * size x ^ 2 :=
  f.send_embed.toGrade.size_pushF_sq _

theorem displ_lift (x y) :
    displ (f.lift x) (f.lift y) = ENNReal.ofReal (X.vol⁻¹) • displ x y :=
  f.send_embed.displ_pushF ..

theorem call_lift (x y s) :
    call (f.lift x) (f.lift y) s = X.vol⁻¹ * call x y s :=
  f.send_embed.call_pushF ..

theorem continuous_lift : Continuous f.lift :=
  f.send_embed.toPush.continuous_pushF

@[simp] theorem simple_lift (x) : Simple (f.lift x) ↔ Simple x := by
  rw [Simple, Simple, show cut (f.lift x) = f.send ∘ cut x from funext (f.cut_lift x),
    Set.range_comp, Set.finite_image_iff f.send_injective.injOn]

theorem pre_lift (e : Y ≅ₒ X) (y) :
    (f.pre e).lift y = f.lift (pushF e.hom.dcomap y) := by
  apply cut_ext; intro t
  rw [cut_lift, pre_send, cut_lift, e.dcomap_embed.toPush.cut_pushF]

theorem pre_lift_dmap (e : Y ≅ₒ X) (x) :
    (f.pre e).lift (pushF e.hom.dmap x) = f.lift x := by
  apply cut_ext; intro t
  rw [cut_lift, e.dmap_embed.toPush.cut_pushF, pre_dmap, cut_lift]

@[simp] theorem cast_lift (h : S = T) (x) : (f.cast h).lift x = f.lift x := by
  subst T; rw [cast_self]

theorem rename_lift (r) (x) :
    (f.rename r).lift x = F.B.move r (f.lift x) := by
  apply cut_ext; intro t
  rw [cut_lift, rename_send, Bank.cut_move, cut_lift]

theorem lift_iso (g : F.Generic Y S) (x) :
    g.lift (pushF (f.iso g).hom.dcomap x) = f.lift x := by
  rw [← pre_lift, pre_iso]

theorem lift_iso_dmap (g : F.Generic Y S) (y) :
    f.lift (pushF (f.iso g).hom.dmap y) = g.lift y := by
  apply cut_ext; intro t
  rw [cut_lift, (f.iso g).dmap_embed.toPush.cut_pushF, send_iso_dmap, cut_lift]

end Generic

namespace Frame
variable {X Y : A.Bundle} (f : F.Frame X S)

theorem neutral_lift (x) :
    F.B.Neutral (f.lift x) ↔ ∀ t, X.DClear (cut x t) := by
  change (∀ t, cut (f.lift x) t ∈ F.B.neutral) ↔ _
  simp only [Generic.cut_lift, f.send_neutral]

theorem step_lift (x) :
    F.B.Step S (f.lift x) ↔ (∀ t, X.DClear (cut x t)) ∧ Simple x := by
  rw [← neutral_lift, ← f.simple_lift x]
  exact ⟨fun h => ⟨h.neutral, h.simple⟩, fun h => ⟨f.lift_on x, h.1, h.2⟩⟩

theorem split_lift (x) :
    F.B.Split S (f.lift x) ↔
      ((∀ t, X.DClear (cut x t)) ∧ Simple x) ∧
      ∀ t, ∃ U, X.DClear U ∧ IsCompl (cut x t) U := by
  rw [← step_lift]
  constructor
  · intro h
    refine ⟨h.toStep, fun t => ?_⟩
    obtain ⟨z, hz, hn, hc⟩ := h.compl t
    obtain ⟨U, rfl⟩ := f.exists_send hz
    rw [Generic.cut_lift, Generic.isCompl_send] at hc
    exact ⟨U, (f.send_neutral U).mp hn, hc⟩
  · intro h
    refine ⟨h.1, fun t => ?_⟩
    obtain ⟨U, hn, hc⟩ := h.2 t
    rw [Generic.cut_lift]
    exact ⟨_, f.send_here U, (f.send_neutral U).mpr hn, f.isCompl_send.mpr hc⟩

/-! Some useful wrappers of `Generic` lemmas to preserve the integral
notation. -/

theorem send_embed : Embed X.rank⁻¹ f.send := f.toGeneric.send_embed

theorem len_send (U) : len (f.send U) = X.rank⁻¹ * len U :=
  f.toGeneric.len_send _

theorem dist_send (U V) : dist (f.send U) (f.send V) = X.rank⁻¹ * dist U V :=
  f.toGeneric.dist_send ..

theorem gap_send (U V) : gap (f.send U) (f.send V) = X.rank⁻¹ * gap U V :=
  f.toGeneric.gap_send ..

theorem len_lift (x) : len (f.lift x) = X.rank⁻¹ * len x :=
  f.toGeneric.len_lift _

theorem pair_lift (x y) : pair (f.lift x) (f.lift y) = X.rank⁻¹ * pair x y :=
  f.toGeneric.pair_lift ..

theorem gap_lift (x y) : gap (f.lift x) (f.lift y) = X.rank⁻¹ * gap x y :=
  f.toGeneric.gap_lift ..

theorem d1_lift (x y) : d1 (f.lift x) (f.lift y) = X.rank⁻¹ * d1 x y :=
  f.toGeneric.d1_lift ..

theorem dist_lift_sq (x y) :
    dist (f.lift x) (f.lift y) ^ 2 = X.rank⁻¹ * dist x y ^ 2 :=
  f.toGeneric.dist_lift_sq ..

theorem size_lift_sq (x) : size (f.lift x) ^ 2 = X.rank⁻¹ * size x ^ 2 :=
  f.toGeneric.size_lift_sq _

theorem displ_lift (x y) :
    displ (f.lift x) (f.lift y) = ENNReal.ofReal (X.rank⁻¹) • displ x y :=
  f.toGeneric.displ_lift ..

theorem call_lift (x y s) :
    call (f.lift x) (f.lift y) s = X.rank⁻¹ * call x y s :=
  f.toGeneric.call_lift ..

theorem pre_send (e : Y ≅ᵦ X) (V) :
    (f.pre e).send V = f.send (e.fiber.hom.dcomap V) :=
  f.toGeneric.pre_send e.fiber V

theorem pre_dmap (e : Y ≅ᵦ X) (U) :
    (f.pre e).send (e.fiber.hom.dmap U) = f.send U :=
  f.toGeneric.pre_dmap e.fiber U

theorem pre_lift (e : Y ≅ᵦ X) (y) :
    (f.pre e).lift y = f.lift (pushF e.fiber.hom.dcomap y) :=
  f.toGeneric.pre_lift e.fiber y

theorem pre_lift_dmap (e : Y ≅ᵦ X) (x) :
    (f.pre e).lift (pushF e.fiber.hom.dmap x) = f.lift x :=
  f.toGeneric.pre_lift_dmap e.fiber x

@[simp] theorem cast_self : f.cast rfl = f := by
  apply Frame.ext
  exact congrArg Generic.coord f.toGeneric.cast_self

theorem cast_send (h : S = T) (U) : (f.cast h).send U = f.send U :=
  f.toGeneric.cast_send h U

theorem cast_lift (h : S = T) (x) : (f.cast h).lift x = f.lift x :=
  f.toGeneric.cast_lift h x

theorem rename_send (r) (U) :
    (f.rename r).send U = F.B.rename r (f.send U) :=
  f.toGeneric.rename_send ..

theorem rename_lift (r) (x) :
    (f.rename r).lift x = F.B.move r (f.lift x) :=
  f.toGeneric.rename_lift ..

theorem tens_send (g : F.Frame Y T) (d) (U V) :
    (f.tens g d).send (U ⊗ᵈ V) = f.send U ⊓ g.send V :=
  f.toGeneric.tens_send g.toGeneric d U V

theorem tens_send_left (g : F.Frame Y T) (d) (U) :
    (f.tens g d).send (U ⊗ᵈ ⊤) = f.send U :=
  f.toGeneric.tens_send_left g.toGeneric d U

theorem tens_send_right (g : F.Frame Y T) (d) (V) :
    (f.tens g d).send (⊤ ⊗ᵈ V) = g.send V :=
  f.toGeneric.tens_send_right g.toGeneric d V

theorem pre_iso (g : F.Frame Y S) : g.pre (f.iso g) = f := by
  apply Frame.ext
  exact congrArg Generic.coord (f.toGeneric.pre_iso g.toGeneric)

theorem send_iso (g : F.Frame Y S) (U) :
    g.send ((f.iso g).fiber.hom.dcomap U) = f.send U :=
  f.toGeneric.send_iso g.toGeneric U

theorem send_iso_dmap (g : F.Frame Y S) (V) :
    f.send ((f.iso g).fiber.hom.dmap V) = g.send V :=
  f.toGeneric.send_iso_dmap g.toGeneric V

theorem lift_iso (g : F.Frame Y S) (x) :
    g.lift (pushF (f.iso g).fiber.hom.dcomap x) = f.lift x :=
  f.toGeneric.lift_iso g.toGeneric x

theorem lift_iso_dmap (g : F.Frame Y S) (y) :
    f.lift (pushF (f.iso g).fiber.hom.dmap y) = g.lift y :=
  f.toGeneric.lift_iso_dmap g.toGeneric y

end Frame

/-! ### Action on a frame -/

namespace Generic

variable {X Y : A.G.Obj} {f : F.Generic X S} {g : Gate} {e : X ≅ₒ X}

theorem Handles.send (h : f.Handles g e) (U) :
    f.send (e.hom.dcomap U) = F.B.gate g (f.send U) := h U

theorem Handles.lift (h : f.Handles g e) (x) :
    f.lift (pushF e.hom.dcomap x) = F.B.act g (f.lift x) := by
  apply cut_ext; intro t
  rw [cut_lift, e.dcomap_embed.toPush.cut_pushF, Bank.cut_act, cut_lift, h.send]

theorem Handles.send_dmap (h : f.Handles g e) (U) :
    f.send (e.hom.dmap U) = F.B.gate g⁻¹ (f.send U) := by
  have h' := congrArg (F.B.gate g⁻¹) (h.send (e.hom.dmap U))
  rw [e.dcomap_dmap, map_inv, RIso.inv_apply_apply] at h'
  rw [map_inv]; exact h'.symm

theorem Handles.lift_dmap (h : f.Handles g e) (x) :
    f.lift (pushF e.hom.dmap x) = F.B.act g⁻¹ (f.lift x) := by
  apply cut_ext; intro t
  rw [cut_lift, e.dmap_embed.toPush.cut_pushF, Bank.cut_act, cut_lift, h.send_dmap]

theorem Handles.cast (h : f.Handles g e) (k : S = T) : (f.cast k).Handles g e := by
  subst T; rw [cast_self]; exact h

theorem Handles.transport (h : f.Handles g e) (z : F.Generic Y S) :
    z.Handles g ((z.iso f).trans (e.trans (f.iso z))) := by
  intro U
  change z.send ((((f.iso z).hom.comp e.hom).comp (z.iso f).hom).dcomap U) = _
  rw [Hom.comp_dcomap, Hom.comp_dcomap, f.send_iso, h.send, z.send_iso]

theorem handles_page_left (f : F.Generic X S) {s : Finset ℕ} (hg : g.On s) (d) :
    ((F.page s).toGeneric.tens f d).Handles g ((w.act s g hg).fiber.tens (.refl X)) :=
  fun U => F.gate_left s hg f.coord d U

theorem handles_page_right (f : F.Generic X S) {s : Finset ℕ} (hg : g.On s) (d) :
    (f.tens (F.page s).toGeneric d).Handles g ((Iso.refl X).tens (w.act s g hg).fiber) :=
  fun U => F.gate_right s hg f.coord d U

end Generic

theorem handles_page (F : Frames w) {s : Finset ℕ} {g : Gate} (hg : g.On s) :
    (F.page s).Handles g (w.act s g hg).fiber :=
  fun U => F.gate_page s hg U

namespace Frame
variable {X Y : A.Bundle} (f : F.Frame X S) {s : Finset ℕ} {g : Gate}

theorem handles_page_left (hg : g.On s) (d) :
    ((F.page s).tens f d).Handles g ((w.act s g hg).fiber.tens (.refl X.fiber)) :=
  f.toGeneric.handles_page_left hg d

theorem handles_page_right (hg : g.On s) (d) :
    (f.tens (F.page s) d).Handles g ((Iso.refl X.fiber).tens (w.act s g hg).fiber) :=
  f.toGeneric.handles_page_right hg d

/-- Lift any gate to an integral isomorphism on a frame
whose support contains its bit addresses. -/
theorem exists_handles (hg : g.On s) (hs : bits s ⊆ S) :
    ∃ e : X ≅ᵦ X, f.Handles g e.fiber := by
  let r := F.frame (S \ bits s)
  have d : Disjoint (bits s) (S \ bits s) := Finset.disjoint_sdiff
  have eq : bits s ∪ (S \ bits s) = S := Finset.union_sdiff_of_subset hs
  let t := ((F.page s).tens r d).cast eq
  let e := (F.real_tensor (Realized.of_iso (w.act s g hg))
    (Realized.refl (w.base (S \ bits s)))).iso
  have h : t.Handles g e.fiber := (r.handles_page_left hg d).cast eq
  exact ⟨(f.iso t).trans (e.trans (t.iso f)), h.transport f.toGeneric⟩

end Frame

end OAI.NumberTheory.BSD.C14.Frames
