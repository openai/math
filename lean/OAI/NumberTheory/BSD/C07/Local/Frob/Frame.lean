module
import OAI.NumberTheory.BSD.Central.Point.RegularOps
import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.C03.Coord.Global
public import OAI.NumberTheory.BSD.C07.Local.Frob.API
public import OAI.NumberTheory.BSD.C07.Local.Frob.Realize
public import OAI.NumberTheory.BSD.C07.Local.Frob.Encode

/-!
# Coordinates at a residue point

Pass to a monomial frame for the horizontal actions. This lets us
apply the matrix-action Frobenius comparison also to the literal
horizontal actions via conjugation. We separate the relatively
small interface `Frame` to avoid propagating construction dependencies
through the arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07.Frob

open Lit Filter Horiz
open RankCircuits.EC (Geo Weight)
open ShaFiniteness Stage Obj

abbrev multiplierP (S : ArithSys) (E : Geo) (P : S.A.Point)
    (x : ℝ) (u v : ℚ) (f : ℕ+ → MarkVal) :
    horizontal S P u ⟶ₒ horizontal S P v :=
  P.rhom _ _ (Zmul S.coord E (tag x) u v f)


variable {p : Nat.Primes}

structure Frame (S : ArithSys) (E : Geo) (P : S.A.Point) (e : Pad p) where
  good : E.Good p
  R : Realizer (RingAt e) P.D
  l : AG.Air.Lift E p
  chart (w : ℚ) : horizontal S P w ≅ₒ R.line w
  compatible {x : ℝ} {w : ℚ} {f d} (hw : 0 ≤ w) (hf : OK E (w • (tag x).sq) f d)
      {z : SeqA E (RingAt e)} (hz : Form x w f z)
      {u v : ℚ} (hu : 0 < u) (hv : w + u = v) :
    Fit z w ∧
      (chart v).hom ∘ₒ multiplierP S E P x u v f =
        R.mu u v z ∘ₒ (chart u).hom

variable {S : ArithSys} {E : Geo} {P : S.A.Point} {e : Pad p}
  {u v w : ℚ}


private lemma bij_zero {C : Stage} [C.Strict] {X Y : C.Obj} (f : X ⟶ₒ Y)
    (hx : X.vol = 0) (hy : Y.vol = 0) : Function.Bijective f :=
  ⟨Hom.rk_eq_src.mp (f.rk_le_src.antisymm (hx.trans_le f.rk_nonneg)),
    Hom.rk_eq_tgt.mp (f.rk_le_tgt.antisymm (hy.trans_le f.rk_nonneg))⟩

private lemma volZero {C : Stage} {A : ValuationSubring Kalg} (R : Realizer A C)
    (hw : w ≤ 0) : (R.line w).vol = 0 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense ?_) (vol_nonneg _)
  intro r hr
  apply R.vol_upper
  let n := Fintype.card (Weight 0)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp K_tendsto).eventually
    (eventually_ge_atTop ((n:ℝ)/r))] with D h
  change (Fintype.card (Weight (powerNat w D)) : ℝ) ≤ _
  rw [powerNat_eq_zero (by exact_mod_cast hw)]
  exact (div_le_iff₀' hr).mp h

lemma vol_horizontal (S : ArithSys) (P : S.A.Point) (w : ℚ) :
    (horizontal S P w).vol = max (w:ℝ) 0 := by
  rw [horizontal, P.vol_obj, Horiz.Z, S.coord.rank_obj]
  exact rank_unarySpace _ S.coord.large

section
variable [UnaryAPI] [AG.Curve.CoordAPI] [AG.Curve.PtAPI] [AG.Curve.MonomialAPI]
  [AG.ToSAPI] [AG.Curve.ThetaAPI]

lemma form_match (hp : E.Good p)
    {x : ℝ} {f d} (hw : 0 ≤ w) (hf : OK E (w • (tag x).sq) f d)
    {z : SeqA E (RingAt e)} (hz : Form x w f z)
    (hu : 0 < u) (hv : w + u = v) :
    Match (Zmat E (tag x) u v f) z w := by
  have uv : u ≤ v := (le_add_of_nonneg_left hw).trans_eq hv
  have he : v-u = w := sub_eq_iff_eq_add.mpr hv.symm
  rw [← he] at hf
  refine ⟨hu,hw,hv,?_,⟨rfl,d,Zmat_cost rfl hf⟩,?_⟩
  · have := valRing.smooth Kalg e hp
    filter_upwards [hz]
    rintro D ⟨t,ht,r,_⟩
    exact r.wt ht
  · filter_upwards [hz, eventually_neZero hu, eventually_neZero (hu.trans_le uv),
      eventually_powerNat_add hw hu.le, Zmat_expansion rfl hu uv hf]
    rintro D ⟨t,ht,r,h⟩ h1 h2 eq g
    rw [he] at g
    rw [hv] at eq
    apply conjugate_of_functions _ g
    intro j
    rw [← h]
    exact r.expand_wrap ht x eq.symm j

lemma frame_exists [AC.Coord.LocalAPI] [AG.UnaryBasisAPI]
    (hp : E.Good p) (hs : Supported S P e) :
    Nonempty (Frame S E P e) := by
  have hb w : Function.Bijective (hs.rebase E w) := by
    rcases le_or_gt w 0 with hw|hw
    · refine bij_zero _ ?_ (volZero _ hw)
      exact (vol_horizontal S P w).trans (max_eq_right (by exact_mod_cast hw))
    · exact hs.rebase_bijective hp hw
  obtain ⟨l⟩ := AG.Air.exists_lift hp
  refine ⟨hp, hs.realize, l, fun w => ⟨_,hb w⟩, ?_⟩
  intro x w f d hw hf z hz u v hu hv
  have m := form_match hp hw hf hz hu hv
  rw [multiplierP, Zmul_def]
  exact ⟨m.fit, hs.rebase_match hp m⟩
end

namespace Frame
variable (F : Frame S E P e)


/-- The left horizontal presentation (towards the common frame).
This also uses nonpositive widths; then both sides have zero volume. -/
def inLeft {u u' : ℚ} (h : p.val * u = u') :
    P.D.copies (Fin p.val) (horizontal S P u) ≅ₒ F.R.line u' :=
  (Iso.pi (fun _ => F.chart u)).trans ⟨F.R.comparison F.l u u', by
    rcases le_or_gt u 0 with hu|hu
    · apply bij_zero
      · simp [copies, vol_pi, volZero _ hu]
      · exact volZero _ (h ▸ mul_nonpos_of_nonneg_of_nonpos (by positivity) hu)
    · exact F.R.comparison_bijective F.l ((by decide : 2 < 5).trans_le F.good.1) hu h⟩

lemma inLeft_hom {u u' : ℚ} (h : p.val * u = u') :
    (F.inLeft h).hom = F.R.comparison F.l u u' ∘ₒ Hom.piMap (fun _ => (F.chart u).hom) :=
  rfl

variable {x : ℝ} {z : SeqA E (RingAt e)}

include F in
lemma fit {f d} (hw : 0 ≤ w) (hf : OK E (w • (tag x).sq) f d)
    (hz : Form x w f z) : Fit z w :=
  (F.compatible hw hf hz zero_lt_one rfl).1


end Frame

lemma raw_tag (x : ℝ) (w : ℚ) : RawWidth true (w • (tag x).sq) :=
  ((Axis.goodWidth (tag x) rfl).qsmul
    (FMat.In.sq (Finset.mem_singleton_self _)) (by simp [AllDiv,tag]) w).toRawWidth

namespace Frame

variable (F : Frame S E P e)
variable {x : ℝ} {z : SeqA E (RingAt e)} {s : MarkVal} [OKAPI]

include F in
lemma fit_mark (hw : 0 ≤ w) (hs : s ∈ marks E (w • (tag x).sq))
    (hz : Form x w (pluck s) z) : Fit z w :=
  F.fit hw (ok_pluck (raw_tag ..) hs) hz

variable [UnaryAPI]

lemma chart_action (hw : 0 ≤ w) (hs : s ∈ marks E (w • (tag x).sq))
    (hz : Form x w (pluck s) z) (hu : 0 < u) (hv : w + u = v) :
    (F.chart v).hom ∘ₒ action S E P (tag x) u v s =
      F.R.mu u v z ∘ₒ (F.chart u).hom := by
  have hs' : s ∈ marks E ((v-u) • (tag x).sq) :=
    (show w = v-u from (eq_sub_iff_add_eq).mpr hv) ▸ hs
  rw [action, ← (P.sync_map _).rhom_eq, Zop_fiber _ rfl hs']
  exact (F.compatible hw (ok_pluck (raw_tag ..) hs) hz hu hv).2

lemma inLeft_action (hw : 0 ≤ w) (hs : s ∈ marks E (w • (tag x).sq))
    (hz : Form x w (pluck s) z) (hu : 0 < u) (hv : w + u = v)
    {u' v' : ℚ} (h : p.val * u = u') (h' : p.val * v = v') :
    (F.inLeft h').hom ∘ₒ Hom.piMap (fun _ => action S E P (tag x) u v s) =
      F.R.mu u' v' (raise F.l z) ∘ₒ (F.inLeft h).hom := by
  rw [inLeft_hom, inLeft_hom, Hom.assoc, Hom.piMap_comp, F.chart_action hw hs hz hu hv,
    ← Hom.piMap_comp, ← Hom.assoc,
    ← F.R.comparison_natural F.l (F.fit_mark hw hs hz) hu hv h, Hom.assoc]

end Frame

/-! ## Comparing packet cuts -/

open HeckeWeil.AR AG IsLocalRing

/-- Depth-gap inclusions of flags with matching lengths imply equality. -/
private lemma flags_equal {C : Stage} [C.Strict] {X : C.Obj} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (vol : X.vol = c*b)
    {F G : ℝ → X.Cut} (af : Antitone F) (ag : Antitone G)
    (lf : ∀ t, len (F t) = c*(b - min b (max t 0)))
    (lg : ∀ t, len (G t) = c*(b - min b (max t 0)))
    (gap : ∀ r s : ℚ, 0 < s → s < r → (r:ℝ) < b → F r ≤ G s)
    (t : ℝ) : F t = G t := by
  apply eq_of_len_eq _ ((lf t).trans (lg t).symm)
  suffices F t ⊔ G t = G t from this ▸ le_sup_left
  symm
  apply eq_of_len_eq le_sup_right ((len_mono le_sup_right).antisymm ?_)
  rw [lg]
  rcases le_or_gt t 0 with h|h
  · rw [max_eq_right h, min_eq_right hb.le, sub_zero, ← vol]
    exact len_mono (show _ ≤ (⊤:X.Cut) from le_top)
  rw [max_eq_left h.le]
  rw [← div_le_iff₀' hc]
  by_contra! bad
  have pos := lt_min hb h
  obtain ⟨s, hs, hst⟩ := exists_rat_btwn
    (max_lt pos (show b - len (F t ⊔ G t) / c < min b t by linarith))

  obtain ⟨r,hsr,hr⟩ := exists_rat_btwn hst
  rw [max_lt_iff] at hs
  rw [lt_min_iff] at hr hst
  have hle : len (F t ⊔ G t) / c ≤ b - s := by
    have hfg := gap r s (Rat.cast_pos.mp hs.1) (Rat.cast_lt.mp hsr) hr.1
    have hl := len_mono (sup_le ((af hr.2.le).trans hfg) (ag hst.2.le))
    rwa [lg, max_eq_left hs.1.le, min_eq_right hst.1.le, ← div_le_iff₀' hc] at hl
  linarith [hs.2]

/-- Each site flag is defined by an integral power multiplier. -/
structure Germ (S : ArithSys) (P : S.A.Point) (g : Dyad) (d : ℕ)
    (z : Air E (RingAt e) false) : Prop where
  weight : Air.Wt z d
  anti (v : ℚ) (hv : 0 < v) : Antitone (siteK S E P v g)
  length (v : ℚ) (hv : 0 < v) (t : ℝ) :
    len (siteK S E P v g t) = (v:ℝ) - min (v:ℝ) (max t 0)
  cut {r u v : ℚ} (hr : 0 < r) (hu : 0 < u) (hv : (d:ℚ)*r + u = v) :
    ∃ x f k, OK E (((d:ℚ)*r) • (tag x).sq) f k ∧ Form x (d*r) f (power z r) ∧
      siteK S E P v g (d*r) = (multiplierP S E P x u v f).range

namespace Frame

variable (F : Frame S E P e)
variable {d : ℕ} {z z' : Air E (RingAt e) false} {g g' : Dyad}


lemma chart_cut (h : Germ S P g d z)
    {r : ℚ} (hr : 0 < r) (hu : 0 < u) (hv : (d:ℚ)*r + u = v) :
    (F.chart v).hom.map (siteK S E P v g (d*r)) =
      (F.R.mu u v (power z r)).range := by
  obtain ⟨x,f,k,ok,form,hf⟩ := h.cut hr hu hv
  rw [hf, ← Hom.range_comp, (F.compatible (by positivity) ok form hu hv).2,
    Hom.range_comp, Hom.range_eq_top.mpr (F.chart u).surjective, Hom.map_top]

lemma cut (h : Germ S P g d z) (h' : Germ S P g' d z') (hd : 0 < d)
    (he : Air.phi p (Air.map (residue _) z) = (Air.map (residue _) z')^p.val)
    {v' : ℚ} (hv : 0 < v) (ev : p.val*v = v') (t : ℝ) :
    (F.inLeft ev).hom.map (Cut.pi fun _ => siteK S E P v g t) =
      (F.chart v').hom.map (siteK S E P v' g' (p.val*t)) := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hp' : 0 < (p.val:ℚ) := by exact_mod_cast p.property.pos
  have hv' : 0 < v' := ev ▸ mul_pos hp' hv
  refine flags_equal (Rat.cast_pos.mpr hv) hp ?_
    (F := fun t => (F.inLeft ev).hom.map (Cut.pi fun _ => siteK S E P v g t))
    (G := fun t => (F.chart v').hom.map (siteK S E P v' g' (p.val*t)))
    ?_ ?_ ?_ ?_ ?_ t
  · rw [F.R.line_vol hv', ← ev, Rat.cast_mul, Rat.cast_natCast]
  · intro a b lt
    exact Hom.map_mono _ (Cut.pi_mono fun _ => h.anti v hv lt)
  · intro a b lt
    exact Hom.map_mono _ (h'.anti v' hv' (mul_le_mul_of_nonneg_left lt hp.le))
  · intro s
    rw [Hom.len_map_of_injective (F.inLeft ev).injective, Cut.len_pi]
    simp only [h.length v hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro s
    rw [Hom.len_map_of_injective (F.chart v').injective, h'.length v' hv', ← ev,
      Rat.cast_mul, Rat.cast_natCast, mul_sub, mul_min_of_nonneg _ _ hp.le,
      mul_max_of_nonneg _ _ hp.le, mul_zero]
  · intro r s hs lt hr
    have hrv : r < v := Rat.cast_lt.mp hr
    let a := r/d
    let b := s/d
    have ha : d*a = r := mul_div_cancel₀ _ (by positivity)
    have hb : d*b = s := mul_div_cancel₀ _ (by positivity)
    have hb0 : 0 < b := div_pos hs (by positivity)
    have hlt : b < a := by unfold b a; gcongr

    have ha' : d*a + (v-r) = v := by rw [ha]; ring
    have hb' : d*(p.val*b) + (p.val*(v-s)) = v' := by
      rw [mul_left_comm, hb, ← ev]
      ring
    have hu := sub_pos.mpr hrv
    obtain ⟨f,hf⟩ := F.R.comparison_power F.l h.weight h'.weight (c:=1)
      (he.trans (one_smul _ _).symm) hb0.le hlt hu ha' ev hb'
    have hcast : (p.val:ℝ) * s = (d:ℝ)* ↑((p.val:ℚ)*b) := by
      rw [← hb, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, mul_left_comm]
    rw [inLeft_hom, Hom.comp_map, Cut.piMap_map_pi, ← ha, Rat.cast_mul, Rat.cast_natCast,
      hcast, F.chart_cut h' (mul_pos hp' hb0)
        (mul_pos hp' (sub_pos.mpr (lt.trans hrv))) hb']
    simp_rw [F.chart_cut h (hb0.trans hlt) hu ha']
    rw [← Cut.piMap_range, ← Hom.range_comp, hf, Hom.range_comp]
    exact (Hom.map_mono _ le_top).trans_eq (Hom.map_top _)

end Frame

end OAI.NumberTheory.BSD.C07.Frob
