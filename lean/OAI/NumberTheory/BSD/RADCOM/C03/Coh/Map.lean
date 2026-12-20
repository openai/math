module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection

/-!
# Strict morphisms of coherent arithmetic categories

Preservation results. In particular
* `F.g` is length preserving;
* `F.c` reflects bundles; `F.g` and `F.c` reflect cut comparison
  on each object (in particular they are faithful).

The latter **does not** in general mean injectivity on objects or
all cuts. Also we don't assert reflection of regularity or integrality.
See stronger maps separately.
-/

set_option maxHeartbeats 60000

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

/-- Reflection from reflection of zero objects. -/
theorem reflects_of_full {C D : Sheet} [C.Ab] (F : C.Map D) [F.Total] [F.PP]
    (h : ∀ X, (F.ob X).full = ⊥ → X.full = ⊥) : F.Reflects := by
  have reflect {X : C.Ob} {U : C.Cut} (u : U ≤ X.full) (e : F.cut U = ⊥) : U = ⊥ := by
    rw [← Ob.full_sub_eq_bot u]
    apply h
    have m := F.mono_arrT (X.mono_incl U)
    have eq := m.src_full_eq_bot
    rw [F.src_arr, Ob.src_incl, ← F.cut_imT, Ob.im_incl u] at eq
    exact eq.mpr e
  constructor
  intro X _ U V u v le
  have eq : (X.proj V).map U = ⊥ := by
    apply reflect ((X.proj V).map_le_full U)
    rwₒ [F.cut_mapT]
    apply le_bot_iff.mp
    apply le_trans ((F.arr (X.proj V)).map_mono le)
    rwₒ [← F.cut_mapT, Ob.map_proj_self, F.cut_bot]
  rwa [Arr.map_eq_bot_iff (by wt), Ob.ker_proj v] at eq

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

/-! ## General reflection criteria -/

section
variable {W V : Coh} (c : W.C.Map V.C) [c.Total] [c.PP]
variable (r : ∀ A, V.r (c.ob A) = W.r A) (d : ∀ A, V.d (c.ob A) = W.d A)
include r d

theorem reflects : c.Reflects := by
  apply c.reflects_of_full
  intro A e
  have t : W.Tor A := by
    rw [Tor, ← r, ← Tor, V.tor_iff, ← V.η.cut_fullT, e, V.η.cut_bot]
  apply t.full_eq_bot
  rw [← d, Coh.d, e, V.charge.zero]

theorem bundle_of_ob {A} (h : V.Bundle (c.ob A)) : W.Bundle A := by
  rw [W.bundle_iff]
  intro U u e
  rw [← Ob.full_sub_eq_bot u]
  have t := (W.tor_sub u).mpr e
  apply t.full_eq_bot
  have b := h.of_mono (c.arr_on (A.incl_on U)) (c.mono_arrT (A.mono_incl U))
  have t' : V.Tor (c.ob (A.sub U)) := (r _).trans t.r_eq
  rw [← d, Coh.d, b.full_eq_bot t', V.charge.zero]

end

/-! ## Morphisms -/

namespace Map

variable {W V : Coh} [W.Strict] [V.Strict] (F : W.Map V)
variable {A B : W.C.Ob} {U D : W.C.Cut} {f : W.C.Arr} {X Y : W.G.Cut}

theorem r (A) : V.r (F.c.ob A) = W.r A := by
  rw [Coh.r, F.eta_ob, F.rk]
  rfl

instance length_preserving : F.g.LengthPreserving :=
  .of_rk fun X _ => F.rk X

instance reflects_g : F.g.Reflects :=
  F.g.reflects_of_length

instance reflects_c : F.c.Reflects :=
  reflects F.c F.r F.d

theorem preserves : F.c.Preserves W.charge V.charge :=
  Sheet.Map.Preserves.of_obj fun A _ => F.d A

theorem charge (u : U ≤ A.full) : V.charge (F.c.cut U) = W.charge U :=
  F.preserves (by wt) u

theorem charge_gap (u : U ≤ A.full) (v : D ≤ A.full) :
    V.charge.gap (F.c.cut U) (F.c.cut D) = W.charge.gap U D :=
  F.preserves.gap (by wt) u v

theorem charge_d1 (u : U ≤ A.full) (v : D ≤ A.full) :
    V.charge.d1 (F.c.cut U) (F.c.cut D) = W.charge.d1 U D :=
  congrArg₂ (· + ·) (F.charge_gap u v) (F.charge_gap v u)

theorem len_cut {A : W.G.Ob} (x : X ≤ A.full) : len (F.g.cut X) = len X :=
  F.g.len_cut (by wt) x

theorem gap_cut {A : W.G.Ob} (x : X ≤ A.full) (y : Y ≤ A.full) :
    gap (F.g.cut X) (F.g.cut Y) = gap X Y :=
  F.g.gap_cut (by wt) x y

theorem dist_cut {A : W.G.Ob} (x : X ≤ A.full) (y : Y ≤ A.full) :
    dist (F.g.cut X) (F.g.cut Y) = dist X Y :=
  F.g.dist_cut (by wt) x y

theorem eta_cut (U) : V.η.cut (F.c.cut U) = F.g.cut (W.η.cut U) := by
  induction U using Cut.induction_sup with
  | single A U u =>
    rw [← Ob.im_incl u, F.c.cut_imT, V.η.cut_imT, F.eta_arr, W.η.cut_imT, F.g.cut_imT]
  | sup U D ih ik =>
    rw [F.c.cut_sup, V.η.cut_sup, ih, ik, W.η.cut_sup, F.g.cut_sup]

theorem tor_iff : V.Tor (F.c.ob A) ↔ W.Tor A := by
  rw [Tor, Tor, F.r]

@[wt] theorem tor (t : W.Tor A) : V.Tor (F.c.ob A) := F.tor_iff.mpr t

theorem bundle_iff : V.Bundle (F.c.ob A) ↔ W.Bundle A :=
  ⟨bundle_of_ob F.c F.r F.d, F.bundle⟩

attribute [wt] bundle

/-! ## Saturation and regularity -/

theorem saturated_iff (u : U ≤ A.full) :
    V.Saturated (F.c.ob A) (F.c.cut U) ↔ W.Saturated A U := by
  constructor
  · intro h
    refine ⟨u, ?_⟩
    rw [← F.bundle_iff, F.c.ob_quotT u]
    exact h.bundle
  · intro h
    refine ⟨F.c.cut_le_fullT u, ?_⟩
    rw [← F.c.ob_quotT u, F.bundle_iff]
    exact h.bundle

@[wt] theorem saturated (h : W.Saturated A U) :
    V.Saturated (F.c.ob A) (F.c.cut U) := (F.saturated_iff h.le).mpr h

@[wt] theorem host (h : W.Host A X) : V.Host (F.c.ob A) (F.g.cut X) := by
  refine ⟨F.bundle h.bundle, ?_⟩
  rw [F.eta_ob]
  exact F.g.cut_le_fullT h.le

@[wt] theorem reg (h : W.Reg A X) : V.Reg (F.c.ob A) (F.g.cut X) :=
  (F.bundle h.bundle).reg_of_eq (F.c.cut_le_fullT h.sat_le)
    ((F.eta_cut _).trans (congrArg _ h.eta_sat))

theorem cut_sat (h : W.Reg A X) :
    F.c.cut (W.sat A X) = V.sat (F.c.ob A) (F.g.cut X) :=
  ((F.saturated h.saturated).sat_eq (by rw [F.eta_cut, h.eta_sat])).symm

theorem cut_sat_bot (A) : F.c.cut (W.sat A ⊥) = V.sat (F.c.ob A) ⊥ :=
  ((F.saturated (W.saturated_sat_bot A)).sat_eq
    (by rw [F.eta_cut, W.eta_sat_bot, F.g.cut_bot])).symm

theorem deg (h : W.Reg A X) : V.deg (F.c.ob A) (F.g.cut X) = W.deg A X := by
  rw [Coh.deg, ← F.cut_sat h, F.charge h.sat_le, W.charge_sat]

theorem ob_pre (h : W.Reg A X) : F.c.ob (W.pre A X) = V.pre (F.c.ob A) (F.g.cut X) := by
  rw [pre, pre, F.c.ob_subT h.sat_le, F.cut_sat h]

theorem ob_post (h : W.Reg A X) : F.c.ob (W.post A X) = V.post (F.c.ob A) (F.g.cut X) := by
  rw [post, post, F.c.ob_quotT h.sat_le, F.cut_sat h]

theorem arr_inc (h : W.Reg A X) : F.c.arr (W.inc A X) = V.inc (F.c.ob A) (F.g.cut X) := by
  rw [inc, inc, F.c.arr_inclT h.sat_le, F.cut_sat h]

theorem arr_proj (h : W.Reg A X) : F.c.arr (W.proj A X) = V.proj (F.c.ob A) (F.g.cut X) := by
  rw [proj, proj, F.c.arr_projT h.sat_le, F.cut_sat h]

theorem arr_preMap (hf : f :ₒ A ⟶ B) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr f).map X ≤ Y) :
    F.c.arr (W.preMap f X Y) = V.preMap (F.c.arr f) (F.g.cut X) (F.g.cut Y) := by
  rwₒ [preMap, preMap, F.c.src_arr, F.c.tgt_arr, hf.src, hf.tgt,
    F.c.arr_subMapT (h.map_sat_le k hf l), F.cut_sat h, F.cut_sat k]

theorem arr_postMap (hf : f :ₒ A ⟶ B) (h : W.Reg A X) (k : W.Reg B Y)
    (l : (W.η.arr f).map X ≤ Y) :
    F.c.arr (W.postMap f X Y) = V.postMap (F.c.arr f) (F.g.cut X) (F.g.cut Y) := by
  rwₒ [postMap, postMap, F.c.src_arr, F.c.tgt_arr, hf.src, hf.tgt,
    F.c.arr_quotMapT (h.map_sat_le k hf l), F.cut_sat h, F.cut_sat k]

@[wt] theorem visible (h : W.Visible A X) : V.Visible (F.c.ob A) (F.g.cut X) := by
  refine ⟨F.host h.toHost, ?_⟩
  have cont := (F.g.lipschitzOn_cut (F.g.dom_all (W.η.ob A))).continuousOn
  let s := {Y | W.Reg A Y}
  have c : ContinuousWithinAt F.g.cut s X :=
    (cont X h.le).mono (fun _ (u : W.Reg A _) => u.le)
  exact c.mem_closure h.mem_closure (fun _ u => F.reg u)

/-! ## Generic maps -/

variable {p : W.G.Arr}

theorem eta_arr_lift (h : W.Integral A B p) :
    V.η.arr (F.c.arr (W.lift A B p)) = F.g.arr p := by
  rw [F.eta_arr, h.eta_lift]

@[wt] theorem integral (h : W.Integral A B p) :
    V.Integral (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  V.integral (F.bundle h.left) (F.bundle h.right) (by wt) (F.eta_arr_lift h)

theorem arr_lift (h : W.Integral A B p) :
    F.c.arr (W.lift A B p) = V.lift (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  (V.lift_eq (F.bundle h.left) (F.bundle h.right) (by wt) (F.eta_arr_lift h)).symm

@[wt] theorem isom (h : W.Isom A B p) :
    V.Isom (F.c.ob A) (F.c.ob B) (F.g.arr p) :=
  V.isom (F.bundle h.left) (by wt) (F.c.iso_arrT h.iso_lift)
    (F.eta_arr_lift h.toIntegral)

@[wt] theorem below (h : W.Below A B) : V.Below (F.c.ob A) (F.c.ob B) := by
  refine ⟨?_⟩
  rw [F.eta_ob, ← F.g.arr_idT]
  exact F.integral h.toIntegral

theorem arr_incl (h : W.Below A B) :
    F.c.arr (W.incl A B) = V.incl (F.c.ob A) (F.c.ob B) := by
  rw [incl, incl, F.arr_lift h.toIntegral, F.g.arr_idT, F.eta_ob]

theorem ob_transport (a : W.Bundle A) (s : p.src = W.η.ob A) (i : p.Iso) :
    F.c.ob (W.transport A p) = V.transport (F.c.ob A) (F.g.arr p) :=
  (F.isom (W.transport_isom a s i)).transport_eq.symm

theorem eta_on (h : p :ₒ W.η.ob A ⟶ W.η.ob B) :
    F.g.arr p :ₒ V.η.ob (F.c.ob A) ⟶ V.η.ob (F.c.ob B) := by
  rw [F.eta_ob, F.eta_ob]
  exact F.g.arr_on h

@[wt] theorem rational (h : W.Rational A B p) :
    V.Rational (F.c.ob A) (F.c.ob B) (F.g.arr p) := by
  refine ⟨F.bundle h.left, F.bundle h.right, F.eta_on h.on, ?_⟩
  rw [← F.c.ob_plusT, ← F.g.cut_graphT]
  exact F.reg h.graph

theorem pole (h : W.Rational A B p) :
    V.pole (F.c.ob A) (F.c.ob B) (F.g.arr p) = W.pole A B p := by
  rw [Coh.pole, Coh.pole, F.d, ← F.c.ob_plusT, ← F.g.cut_graphT, F.deg h.graph]

theorem ob_domain (h : W.Rational A B p) :
    F.c.ob (W.domain A B p) = V.domain (F.c.ob A) (F.c.ob B) (F.g.arr p) := by
  have s := h.graph.sat_le
  rwₒ [domain, domain, F.c.ob_subT, F.c.cut_mapT,
    F.cut_sat h.graph, F.c.arr_fstT, F.c.ob_plusT, F.g.cut_graphT]

@[wt] theorem comm (h : W.Comm A B) : V.Comm (F.c.ob A) (F.c.ob B) := by
  refine ⟨?_⟩
  rw [F.eta_ob, ← F.g.arr_idT]
  exact F.rational h.toRational

theorem formGap (h : W.Comm A B) :
    V.formGap (F.c.ob A) (F.c.ob B) = W.formGap A B := by
  rw [Coh.formGap, Coh.formGap, F.eta_ob, ← F.g.arr_idT, F.pole h.toRational]

theorem ob_band (h : W.Below A B) :
    F.c.ob (W.band A B) = V.band (F.c.ob A) (F.c.ob B) := by
  rwₒ [band, band, F.c.ob_quotT, F.c.cut_imT, F.arr_incl h]

theorem arr_bandProj (h : W.Below A B) :
    F.c.arr (W.bandProj A B) = V.bandProj (F.c.ob A) (F.c.ob B) := by
  rwₒ [bandProj, bandProj, F.c.arr_projT, F.c.cut_imT, F.arr_incl h]

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
