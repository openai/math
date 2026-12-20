module

public import OAI.NumberTheory.BSD.C03.Tiles.Laminate
public import OAI.NumberTheory.BSD.C03.Form.Embed
public import OAI.NumberTheory.BSD.C03.Place.Defs
import OAI.NumberTheory.BSD.C03.Place.Local
import OAI.NumberTheory.BSD.C03.Sat

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.AC
variable {A : AC}

namespace BarePlace

@[expose] public section

variable (v : A.BarePlace) (B : A.Bundle)

/-- Specialization on rational cuts, as lattices. -/
def rwall (U : B.Cut) (t : ℝ) : v.Lat B :=
  shift (v.embed t B (v.sp t B U)) (max t 0)

abbrev rtile (a b : ℝ) (U : B.Cut) : v.Lat B :=
  tile (v.rwall B) a b U

abbrev rflag (x : F B.Cut) : v.Lat B :=
  laminate (v.rwall B) x

abbrev ValidRFlag (x : F B.Cut) : Prop :=
  ValidLaminate (v.rwall B) B.Good x

end

/-! ### Specialization from shortening -/

variable (v : A.BarePlace) (B : A.Bundle)

-- The infimum subdivision axiom will follow automatically from the
-- supremum one: the latter rewrites a shorter wall as a downward shift
-- of the longer, joined with zero.
private theorem isSpecOn_aux (P : B.Cut → Prop) (bot : P ⊥) (top : P ⊤)
    (D : ∀ t : ℝ, B.Cut → (v.R t B).Cut)
    (short : ∀ {s t} (h : s ≤ t) {U}, P U →
      (v.shorter h B.obj).map (D t U) = D s U)
    (mono : ∀ {U V}, P U → P V → U ≤ V → ∀ t, D t U ≤ D t V)
    (dlen : ∀ t {U}, P U → A.dlen (D t U) = v.n * max t 0 * len U) :
    IsSpecOn (fun U t => shift (v.embed t B (D t U)) (max t 0)) P := by
  let S := fun U t => shift (v.embed t B (D t U)) (max t 0)
  change IsSpecOn S _
  have lo U t : 0 ≤ S U t := by
    have h := shift_mono (max t 0) (v.anchor_le_embed t B (D t U))
    dsimp only at h
    rwa [shift_anchor, neg_add_cancel, anchor_zero] at h
  have hi U t : S U t ≤ anchor (max t 0) :=
    shift_mono _ (v.embed_nonpos t B (D t U))
  have hi' U {t} (ht : 0 ≤ t) : S U t ≤ anchor t :=
    (hi U t).trans (anchor_mono (max_le le_rfl ht))
  have lenS {U} (hu : P U) t : len (S U t) = max t 0 * len U := by
    rw [len_shift, len_embed, dlen _ hu, mul_assoc, mul_div_cancel_left₀ _ v.n_ne_zero,
        Lat.rate_eq]
    ring
  have sup {U} (hu : P U) {s t} (hs : 0 ≤ s) (hst : s ≤ t) :
      S U t ⊔ anchor s = shift (S U (t - s)) s := by
    dsimp only [S]
    rw [← short (sub_le_self t hs) hu, embed_shorter_map, shift_shift,
        max_eq_left (hs.trans hst), max_eq_left (sub_nonneg.mpr hst), sub_add_cancel,
        shift_sup, shift_anchor, neg_sub, sub_add_cancel]
  refine ⟨rfl, bot, top, ?_, ?_, ?_, ?_, ?_, ?_, sup⟩
  · intro U _ t ht
    exact le_antisymm (by simpa [ht] using hi U t) (lo U t)
  · exact fun hu hv h t => shift_mono _ (v.embed_mono t B (mono hu hv h t))
  · exact fun t => (eq_of_len_eq (lo ⊥ t) (by rw [lenS bot]; simp)).symm
  · intro t ht
    exact eq_of_len_eq (hi' ⊤ ht)
      (by rw [lenS top, max_eq_left ht, len_anchor, HeckeWeil.AR.len_top, mul_comm]; rfl)
  · intro U hu t ht; rw [lenS hu, max_eq_left ht]
  · intro U hu s t hs hst
    symm
    have h : S U s ≤ S U t := by
      rw [← shift_le_shift_iff (s := t - s)]
      have h' := sup hu (sub_nonneg.mpr hst) (sub_le_self t hs)
      rw [sub_sub_cancel] at h'
      rw [← h']
      exact sup_le (le_shift _ (sub_nonneg.mpr hst)) (shift_mono _ (lo U t))
    apply eq_of_len_eq (le_inf h (hi' U hs))
    have e := len_val (S U t) (anchor s)
    rw [sup hu hs hst, len_shift, lenS hu, lenS hu, max_eq_left (hs.trans hst),
        max_eq_left (sub_nonneg.mpr hst), len_anchor] at e
    rw [lenS hu, max_eq_left hs]
    linear_combination -e

public theorem isSpecOn : IsSpecOn (v.rwall B) B.Good := by
  refine v.isSpecOn_aux B B.Good B.good_bot B.good_top (fun t => v.sp t B)
    (fun h _ _ => v.shorter_sp h _ _) ?_ (fun t _ hu => v.dlen_sp t hu)
  intro U V _ hv h t
  rw [v.sp_eq, v.sp_eq]
  exact Hom.map_mono _ (B.sat_mono hv h)

public section

theorem rtile_eq (a b : ℝ) (U : B.Cut) :
    v.rtile B a b U =
    shift (v.embed (b - a) B (v.sp (b - a) B U)) (max b a) := by
  rw [rtile, tile, rwall, shift_shift, ← max_add_add_right, sub_add_cancel, zero_add]

theorem rtile_eq_of_le {a b : ℝ} (hab : a ≤ b) (U : B.Cut) :
    v.rtile B a b U =
    shift (v.embed (b - a) B (v.sp (b - a) B U)) b := by
  rw [rtile_eq, max_eq_left hab]

theorem rtile_neg {t : ℝ} (ht : 0 ≤ t) (U : B.Cut) :
    v.rtile B (-t) 0 U = v.embed t B (v.sp t B U) := by
  rw [rtile_eq_of_le v B (neg_nonpos.mpr ht), zero_sub, neg_neg, shift_zero]

theorem len_inf_rwall (X Y : B.Cut) (t : ℝ) :
    len (v.rwall B X t ⊓ v.rwall B Y t) =
      A.dlen (v.sp t B X ⊓ v.sp t B Y) / v.n := by
  rw [rwall, rwall, ← shift_inf, ← BarePlace.embed_inf, len_shift, BarePlace.len_embed,
    BarePlace.Lat.rate_eq]
  ring

theorem rflag_anchor (a : ℝ) : v.rflag B (anchor a) = anchor a :=
  (v.isSpecOn B).laminate_anchor _

theorem rflag_stepFlag {U : B.Cut} (hu : B.Good U) (a b : ℝ) :
    v.rflag B (stepFlag a b U) = v.rtile B a b U :=
  (v.isSpecOn B).laminate_stepFlag hu a b

variable {B} {D : A.Bundle} {U : B.Cut} {V : D.Cut}

theorem validRFlag_simple {x : F B.Cut}
    (hx : Simple x) (good : ∀ s, B.Good (HeckeWeil.AR.cut x s)) :
    v.ValidRFlag B x :=
  (v.isSpecOn B).validLaminate_simple hx good

theorem integral_rtile {f : B.fiber ⟶ₒ D.fiber} (hf : B.Integral D f)
    (hu : B.Good U) (hv : D.Good V) (h : f.map U ≤ V) (a b : ℝ) :
    (v.rtile B a b U).Integral (v.rtile D a b V) f := by
  rw [rtile_eq, rtile_eq, Lat.integral_shift_shift]
  apply (v.integral_embed_iff _ hf.lift ..).mpr
  rw [v.sp_eq, v.sp_eq, ← Hom.comp_map, red_map_comp_proj, Hom.comp_map]
  exact Hom.map_mono _ ((hf.lift.map_le_sat_iff hu hv).mpr h)

theorem mass_rflag {x : F B.Cut} (hx : v.ValidRFlag B x) :
    (v.rflag B x).form.mass = B.mass + v.n * len x := by
  rw [Lat.mass_eq, rflag, hx.len]

end
end BarePlace

namespace Place

variable [A.Tensor] (v : A.Place) (B : A.Bundle)

@[expose] public section

/-- Extended specialization, as lattices. -/
def wall (U : B.Cut) (t : ℝ) : v.Lat B :=
  shift (v.embed t B (v.spec t B U)) (max t 0)

abbrev tile (a b : ℝ) (U : B.Cut) : v.Lat B :=
  HeckeWeil.AR.tile (v.wall B) a b U

abbrev flag (x : F B.Cut) : v.Lat B :=
  laminate (v.wall B) x

abbrev ValidFlag (x : F B.Cut) : Prop :=
  ValidLaminate (v.wall B) (fun _ => True) x

end

public section

theorem isSpec : IsSpec (v.wall B) :=
  (v.isSpecOn_aux B (fun _ => True) trivial trivial (fun t => v.spec t B)
    (fun h _ _ => v.shorter_spec h _ _) (fun _ _ h t => v.spec_mono t B h)
    (fun t _ _ => v.dlen_spec t _ _)).all

theorem tile_eq (a b : ℝ) (U : B.Cut) :
    v.tile B a b U =
    shift (v.embed (b - a) B (v.spec (b - a) B U)) (max b a) := by
  rw [tile, HeckeWeil.AR.tile, wall, shift_shift, ← max_add_add_right, sub_add_cancel, zero_add]

theorem tile_eq_of_le {a b : ℝ} (hab : a ≤ b) (U : B.Cut) :
    v.tile B a b U =
    shift (v.embed (b - a) B (v.spec (b - a) B U)) b := by
  rw [tile_eq, max_eq_left hab]

theorem tile_neg {t : ℝ} (ht : 0 ≤ t) (U : B.Cut) :
    v.tile B (-t) 0 U = v.embed t B (v.spec t B U) := by
  rw [tile_eq_of_le v B (neg_nonpos.mpr ht), zero_sub, neg_neg, shift_zero]

theorem len_inf_wall (X Y : B.Cut) (t : ℝ) :
    len (v.wall B X t ⊓ v.wall B Y t) =
      A.dlen (v.spec t B X ⊓ v.spec t B Y) / v.n := by
  rw [wall, wall, ← shift_inf, ← BarePlace.embed_inf, len_shift, BarePlace.len_embed,
    BarePlace.Lat.rate_eq]
  ring

theorem flag_anchor (a : ℝ) : v.flag B (anchor a) = anchor a :=
  (v.isSpec B).laminate_anchor _

theorem flag_stepFlag (U : B.Cut) (a b : ℝ) :
    v.flag B (stepFlag a b U) = v.tile B a b U :=
  (v.isSpec B).laminate_stepFlag U a b

variable {B} {D : A.Bundle} {U : B.Cut} {V : D.Cut}

theorem validFlag_simple {x : F B.Cut} (hx : Simple x) : v.ValidFlag B x :=
  (v.isSpec B).validLaminate_simple hx

theorem integral_tile {f : B.fiber ⟶ₒ D.fiber} (hf : B.Integral D f)
    (h : f.map U ≤ V) (a b : ℝ) :
    (v.tile B a b U).Integral (v.tile D a b V) f := by
  rw [tile_eq, tile_eq, BarePlace.Lat.integral_shift_shift]
  exact (v.integral_embed_iff _ hf.lift ..).mpr (v.map_spec_le _ hf.lift h)

theorem mass_flag {x : F B.Cut} (hx : v.ValidFlag B x) :
    (v.flag B x).form.mass = B.mass + v.n * len x := by
  rw [BarePlace.Lat.mass_eq, flag, hx.len]

end
end Place
end OAI.NumberTheory.BSD.AC
