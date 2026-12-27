module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Bits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BitSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.TameAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands

/-!
# Tame column estimates

* The arch bit layers from jet masks are cheap on slots.
* The middle-tone differences thus have cheap slot actions by
  geometric decay summation (`Log.Complete.bit_sum`).
* The same follows for the whole tune by factorization.
* Hence game output, and the partition-wide signal, have cheap
  entries given mild control of parameters. No bounds needed
  on level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns

open _root_.CategoryTheory CategoryTheory Common P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {Y : GS ℚ} {a : BSD.Shape} {M : OneMotive Y a}

section estimates

variable [Y.IsSemiAV]

lemma exists_all_atTop {I : Type*} [Finite I] {P : I → ℝ → Prop}
    (hp : ∀ i, ∃ c, P i c)
    (hmono : ∀ i, Monotone (P i)) : ∃ c, ∀ i, P i c := by
  choose b hb using hp
  obtain ⟨c,hc⟩ := (Set.finite_range b).bddAbove
  exact ⟨c,fun i => hmono i (hc ⟨i,rfl⟩) (hb i)⟩

structure Leg.Lite (L : Leg Y) (c : ℝ) : Prop where
  couple (s) : L.couple s ≤ c
  fee (r : Round) (y : PlaceOver arch) : L.fee r y.lab ≤ c * r.w


lemma Round.w_pos (r : Round) : 0 < (r.w : ℝ) := by exact_mod_cast r.pos

lemma Leg.Lite.mono {L : Leg Y} {c d} (h : L.Lite c) (h' : c ≤ d) : L.Lite d where
  couple s := (h.couple s).trans h'
  fee r y := (h.fee r y).trans (mul_le_mul_of_nonneg_right h' r.w_pos.le)

open Interp in
lemma Leg.lite (L : Leg Y) : ∃ c, L.Lite c := by
  obtain ⟨C,_,h⟩ := L.B.b.exists_bound
  obtain ⟨D,hD⟩ := (Set.finite_range L.couple).bddAbove
  refine ⟨max D (constant L.B.M * C),
    fun s => (hD ⟨s,rfl⟩).trans (le_max_left ..), fun r y => ?_⟩
  change L.B.fee r.n r.w (.inl y.val) ≤ _
  rw [L.B.fee_arch _ _ _ y.property, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right ..)) r.w_pos.le
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h _)) (constant_pos _).le

structure Roster.Lite (A : Roster M) (c : ℝ) : Prop where
  length : (A.d : ℝ) ≤ c
  m : (A.m : ℝ) ≤ c
  base (γ b) : |(A.origin.base γ b : ℝ)| ≤ c
  leg (i) : (A.leg i).Lite c

lemma Roster.Lite.mono {A : Roster M} {c d} (h : A.Lite c) (h' : c ≤ d) : A.Lite d :=
  ⟨h.length.trans h', h.m.trans h', fun γ b => (h.base γ b).trans h',
    fun i => (h.leg i).mono h'⟩

lemma Roster.lite (A : Roster M) : ∃ c, A.Lite c := by
  obtain ⟨C,hC⟩ := exists_all_atTop (fun i => (A.leg i).lite)
    (fun _ _ _ le h => h.mono le)
  obtain ⟨D,_,hD⟩ := A.origin.bounded
  let c := max (max (A.d : ℝ) (A.m : ℝ)) (max C D)
  obtain ⟨⟨hd,hm⟩,hc,hb⟩ : ((A.d : ℝ) ≤ c ∧ (A.m : ℝ) ≤ c) ∧ C ≤ c ∧ D ≤ c := by
    rw [← max_le_iff, ← max_le_iff, ← max_le_iff]
  exact ⟨c,hd,hm,fun γ b => (hD γ b).trans hb,fun i => (hC i).mono hc⟩

variable {v : Place ℚ} {s t u : ℝ}

structure Game.Lite (G : Game M v s t u) (c : ℝ) : Prop where
  roster : G.A.Lite c
  w : (G.r.w : ℝ) ≤ c
  inv : (G.r.w : ℝ)⁻¹ ≤ c
  fee : G.seat.F ≤ c
  delay : u - G.pre ≤ c

lemma Game.Lite.mono {G : Game M v s t u} {c d} (h : G.Lite c) (h' : c ≤ d) : G.Lite d :=
  ⟨h.roster.mono h', h.w.trans h', h.inv.trans h', h.fee.trans h', h.delay.trans h'⟩

structure Festival.Lite (F : Festival M v s t u) (c : ℝ) : Prop where
  number : (Fintype.card F.I : ℝ) ≤ c
  game (i) : (F.game i).Lite c

lemma Festival.Lite.mono {F : Festival M v s t u} {c d} (h : F.Lite c) (h' : c ≤ d) : F.Lite d :=
  ⟨h.number.trans h',fun i => (h.game i).mono h'⟩

end estimates

variable {I : Type} {B : Budget I}

lemma cheap_of_le {c f : I → ℝ} (h : ScaledModerate B.v B.T c)
    (hf : ∀ i, 0 ≤ f i) (le : ∀ i, f i ≤ c i) :
    ScaledModerate B.v B.T f :=
  h.of_le' fun i => by rw [abs_of_nonneg (hf i)]; exact le i

section emit

def zoneOf {v : Place ℚ} {X : Type*} (f : Local v X) (s : Set X) : Zone v :=
  ⟨f ⁻¹' s, ⟨isOpen_compl_iff.mp (f.isLocallyConstant sᶜ),f.isLocallyConstant s⟩⟩

private def tag (n : ℕ) (i : Fin (2*n+1)) : ℤ := i.val - (n : ℤ)

private lemma flag_sum {v : Place ℚ} {f : Local v ℤ} {n : ℕ}
    (h : ∀ y, |f y| ≤ (n : ℤ)) :
    ∑ i, tag n i • flag (zoneOf f {tag n i}) = f := by
  refine LocallyConstant.ext fun y => ?_
  have hy := abs_le.mp (h y)
  let i : Fin (2*n+1) := ⟨(f y + n).toNat, by omega⟩
  have he : f y = tag n i := by simp only [tag,i]; omega
  rw [loc_sum, Fintype.sum_eq_single i, LocallyConstant.smul_apply,
    flag_in (show y ∈ zoneOf f {tag n i} from he), smul_eq_mul,mul_one,← he]
  intro j hj
  have hne : y ∉ zoneOf f {tag n j} := by
    intro hy'
    have : tag n j = tag n i := (show f y = tag n j from hy').symm.trans he
    unfold tag at this
    exact hj (Fin.ext (by omega))
  rw [LocallyConstant.smul_apply,flag_out hne,smul_zero]

lemma good_emit {v : I → Place ℚ} {S : ∀ i, Pane (v i)}
    {A : Type*} [Ring A] {L : Plot A} {P : I → Subring A}
    {W : ∀ i, Pole ⥤ RawOver (P i)} (hW : Tidy L B W)
    (hS : WidthOK B (fun i => (S i).τ))
    {f : ∀ i, Local (v i) ℤ} {c : I → ℝ} (hc : ScaledModerate B.v B.T c)
    (h : ∀ i y, |(f i y : ℝ)| ≤ c i) :
    L.GoodOver B (fun i => emit (hW.binary i) (S i) (f i)) := by
  let n i := ⌈|c i|⌉₊
  have hn : ScaledModerate B.v B.T (fun i => n i) :=
    cheap_of_le (hc.abs.add (.const _ _ 1)) (fun _ => Nat.cast_nonneg _)
      (fun _ => (Nat.ceil_lt_add_one (abs_nonneg _)).le)
  have hm : ScaledModerate B.v B.T (fun i => ((2*n i+1 : ℕ) : ℝ)) := by
    push_cast
    exact ((ScaledModerate.const ..).mul hn).add (.const ..)
  let J := Σ i, Fin (2*n i+1)
  let z (j : J) := tag (n j.1) j.2
  have hz : ScaledModerate (B.comp Sigma.fst).v (B.comp Sigma.fst).T (fun j => z j) :=
    (hn.comp Sigma.fst).of_le' fun ⟨i,j⟩ => by
      have : |tag (n i) j| ≤ n i := by unfold tag; rw [abs_le]; omega
      change |(tag (n i) j : ℝ)| ≤ n i
      exact_mod_cast this
  refine (Plot.GoodOver.sum (fits_fin hm) (fun i j =>
    tag (n i) j • (S i).mask (W i) (zoneOf (f i) {tag (n i) j}))
    (hW.fits hS) (hW.fits hS)
    (((hW.pull Sigma.fst).pane_mask (hS.pull Sigma.fst)).zsmul hz)).congr fun i => ?_
  simp_rw [← emit_flag (hW.binary i), ← map_zsmul]
  rw [← map_sum]
  refine congrArg _ (flag_sum (f := f i) (n := n i) ?_)
  exact fun y => by exact_mod_cast (h i y).trans ((le_abs_self _).trans (Nat.le_ceil _))

end emit

variable {S T : I → Pane arch} {d : I → ℝ}

structure Flat (B : Budget I) (S : I → Pane arch) (d : I → ℝ) : Prop where
  eq (i) : (S i).depth = d i • Pole.atBase arch
  cheap : ScaledModerate B.v B.T d

namespace Flat

variable (h : Flat B S d)
include h

lemma value (i) (y : PlaceOver arch) : (S i).depth y.lab = d i := by
  rw [h.eq,Pole.smul_apply,y.atBase_lab,mul_one]

lemma width (i) : (S i).depth.width = d i := by
  rw [h.eq,Pole.width_smul,Pole.width_atBase,mul_one]

lemma nonneg (i) : 0 ≤ d i := by
  rw [← h.width]
  exact Pole.width_nonneg (S i).depth_nonneg

lemma width_ok : WidthOK B (fun i => (S i).depth) :=
  .of_sm (h.cheap.congr (fun i => (h.width i).symm))

lemma top : WidthOK B (fun i => (S i).τ) :=
  WidthOK.pane_iff.mpr (h.cheap.congr (fun i => (h.width i).symm))

lemma pull {J : Type} (p : J → I) : Flat (B.comp p) (fun j => S (p j)) (fun j => d (p j)) :=
  ⟨fun _ => h.eq _, h.cheap.comp p⟩

lemma translate (k : I → Pole) : Flat B (fun i => translate (S i) (k i)) d :=
  ⟨fun i => (translate_depth ..).trans (h.eq i),h.cheap⟩

end Flat

variable [Y.IsSemiAV] (R : Realization) [R.World] (x : I → ℝ)

namespace Leg

variable {L : I → Leg Y} {r : I → Round} {c : I → ℝ}

structure Ready (B : Budget I) (L : I → Leg Y) (r : I → Round) (c : I → ℝ) : Prop where
  cheap : ScaledModerate B.v B.T c
  lite (i) : (L i).Lite (c i)
  w (i) : ((r i).w : ℝ) ≤ c i
  inv (i) : ((r i).w : ℝ)⁻¹ ≤ c i

namespace Ready

variable (h : Ready B L r c)
include h

lemma pull {J : Type} (p : J → I) :
    Ready (B.comp p) (fun j => L (p j)) (fun j => r (p j)) (fun j => c (p j)) :=
  ⟨h.cheap.comp p,fun _ => h.lite _,fun _ => h.w _,fun _ => h.inv _⟩

lemma nonneg (i) : 0 ≤ c i := (r i).w_pos.le.trans (h.w i)

lemma bound (hS : Flat B S d) (i) (y : PlaceOver arch) :
    (S i).depth y.lab + (L i).fee (r i) y.lab ≤ d i + c i * c i :=
  add_le_add (hS.value i y).le (((h.lite i).fee _ _).trans
    (mul_le_mul_of_nonneg_left (h.w i) (h.nonneg i)))

lemma cheap_loss (hd : ScaledModerate B.v B.T d) (s : Bool) :
    ScaledModerate B.v B.T (fun i => (L i).loss (r i) s (d i)) :=
  (cheap_of_le h.cheap (fun i => (L i).couple_nonneg s)
    (fun i => (h.lite i).couple _)).mul
  ((ScaledModerate.const ..).add (hd.mul
    (cheap_of_le h.cheap (fun i => inv_nonneg.mpr (r i).w_pos.le) h.inv)))

section fee

variable (hS : Flat B S d) (hT : Flat B T d)
  (hm : ∀ i, (S i).CanMove ((L i).fee (r i)) (T i))
include hS hT hm

lemma mask {a : ∀ i, Tone (R.sWire (x i)) arch} (e)
    (ha : ∀ i, (L i).Mask (r i) R (x i) e (a i)) :
    R.plot.GoodOver B (fun i => (S i).transport (T i) (a i)) := by
  refine (R.good_transport_mask x (hS.cheap.add (h.cheap.mul h.cheap))
    hS.width_ok hT.width_ok ?_).2
  intro i
  exact ⟨_,_,_,_,_, ((L i).player (r i) R (x i)).fit,
    (L i).B.admissible _ _ (r i).pos e, hm i,
    fun y _ => ⟨h.bound hS i y,ha i y⟩⟩

variable (M) (b : I → M.shape)

lemma diff (s : Bool) (k : I → ℕ) :
    R.plot.GoodOver B (fun i =>
      (S i).transport (T i) ((L i).diff (r i) R (x i) M (b i) s (k i))) := by
  have hu e := h.mask R x hS hT hm e (fun i => (L i).layer_mask _ _ _ M (b i) e (k i))
  refine ((hu (.first s)).sub (hu .last)).congr fun i => ?_
  have ha e := ((L i).layer_paid _ R (x i) M (b i) e (k i)).allows (hm i)
  exact (Pane.transport_sub (R.binary_sWire _) (ha _) (ha _)).symm

lemma album (s) :
    R.plot.GoodOver B (fun i =>
      (S i).transport (T i) ((L i).album (r i) R (x i) M (b i) s)) := by
  let D i := d i + c i * c i
  have hD : ScaledModerate B.v B.T D := hS.cheap.add (h.cheap.mul h.cheap)
  have hd i : 0 ≤ D i := add_nonneg (hS.nonneg i) (mul_self_nonneg _)
  exact (Complete.bit_sum R.complete_plot rate_pos rate_lt_one
    (fun i k => (S i).transport (T i) ((L i).diff (r i) R (x i) M (b i) s k))
    ((h.pull Prod.fst).diff M R _ (hS.pull _) (hT.pull _) (fun _ => hm _) _ s Prod.snd)
    (((h.cheap_loss hD s).mul hD).div_const R.b)
    (fun i k => (L i).rank_diff _ _ _ _ _ _ k (hm i) (hd i) (h.bound hS i))
    (fun i => (r i).n)).congr (fun i => ((L i).album_transport _ _ _ _ _ _ (hm i)).symm)

end fee

variable (M)

lemma tune (b : I → M.shape) (hS : Flat B S d) (hT : Flat B T d)
    (hm : ∀ i, (S i).CanMove ((L i).price (r i)) (T i)) :
    R.plot.GoodOver B (fun i =>
      (S i).transport (T i) ((L i).tune (r i) R (x i) M (b i))) := by
  let k i := (L i).fee (r i)
  have h₁ := hS.translate k
  have h₂ := h₁.translate k
  have ha s := h.mask R x h₂ hT (fun i => canMove_after (canMove_after (hm i))) _
    (fun i => (L i).lead_mask _ _ _ s)
  have hb := h.album M R x h₁ h₂ (fun i => canMove_translate _ _) b
  have hc s := h.mask R x hS h₁ (fun i => canMove_translate _ _) _
    (fun i => (L i).coda_mask _ _ _ s)
  have step s := (hc s).comp ((hb s).neg.comp (ha s))
  refine ((step true).add (step false)).congr fun i => ?_
  rw [(L i).tune_transport _ _ _ _ _ (hm i)]
  dsimp only
  rw [Fintype.sum_bool]

end Ready
end Leg

variable {v : I → Place ℚ} {s t u c : I → ℝ}

namespace Game

variable (G : ∀ i, Game M (v i) (s i) (t i) (u i))
  (hc : ScaledModerate B.v B.T c)
  (h : ∀ i, (G i).Lite (c i)) (b : I → M.shape)
include hc h

lemma good_song (hS : Flat B S d) (hT : Flat B T d)
    (hm : ∀ i, (S i).CanMove ((G i).A.price (G i).r) (T i)) :
    R.plot.GoodOver B (fun i =>
      let P := (G i).score R (x i)
      (S i).transport (T i) (P.mix (P.melody (b i)))) := by
  have hW := R.tidy_sWire B x
  have h₀ := good_emit (f := fun i => (G i).introNote (b i)) hW hS.top hc
    (fun i _ => (h i).roster.base _ _)
  have h₁ := hW.pane_move hS.top hT.top
    (fun i => (hm i).mono ((G i).A.nonneg _))
  let J := Σ i, Fin (G i).A.d
  have hr : Leg.Ready (B.comp Sigma.fst) (fun j : J => (G j.1).A.leg j.2)
      (fun j => (G j.1).r) (fun j => c j.1) :=
    ⟨hc.comp Sigma.fst, fun j => (h j.1).roster.leg _, fun j => (h j.1).w,
      fun j => (h j.1).inv⟩
  have ht := hr.tune M R (fun j => x j.1) (fun j => b j.1)
    (hS.pull _) (hT.pull _) (fun j => (hm j.1).mono ((G j.1).A.le_price _ _))
  have hd := fits_fin (n := fun i => (G i).A.d)
    (cheap_of_le hc (fun _ => Nat.cast_nonneg _) (fun i => (h i).roster.length))
  have hs := Plot.GoodOver.sum hd
    (fun i j => (S i).transport (T i) ((G i).tune R (x i) (b i) j)) h₁.src h₁.tgt ht
  have ha := hs.nsmul (n := fun i => (G i).A.m)
    (cheap_of_le hc (fun _ => Nat.cast_nonneg _) (fun i => (h i).roster.m))
  exact ((h₀.comp h₁).add ha).congr fun i => ((G i).song _ _ _ (hm i)).symm

lemma good (z : I → ℝ)
    (hi : ScaledModerate B.v B.T (fun i => t i - s i))
    (ho : ScaledModerate B.v B.T (fun i => z i - u i)) :
    R.plot.GoodOver B (fun i =>
      (((G i).score R (x i)).signal (R.binary_sWire _)).entry (b i) (z i)) := by
  have hd : ScaledModerate B.v B.T (fun i => (G i).seat.duration) :=
    (hi.add (cheap_of_le hc (fun i => (G i).seat.nonneg) (fun i => (h i).fee))).congr
      (fun i => by rw [Seat.duration,Seat.early]; abel)
  have hp : ScaledModerate B.v B.T (fun i => z i - (G i).pre) :=
    (ho.add (cheap_of_le hc (fun i => sub_nonneg.mpr (G i).pre_le) (fun i => (h i).delay))).congr
      (fun _ => sub_add_sub_cancel ..)
  let d' i := (z i - (G i).pre)⁺
  have hq : ScaledModerate B.v B.T d' := hp.max (.const _ _ 0)
  have hT : Flat B (fun i => archBand (G i).pre (z i)) d' :=
    ⟨fun _ => Pane.band_depth ..,hq⟩
  exact Score.good (R.tidy_sWire B x) (fun i => (G i).score R (x i)) b z hd hq
    (good_song R x G hc h b (hT.translate _) hT (fun i => (G i).seat.move (G i).funds _))

end Game

/-- Estimate on the finished column. -/
lemma Festival.good
    (F : ∀ i, Festival M (v i) (s i) (t i) (u i))
    (hc : ScaledModerate B.v B.T c)
    (h : ∀ i, (F i).Lite (c i))
    (b : I → M.shape) (z : I → ℝ)
    (hi : ScaledModerate B.v B.T (fun i => t i - s i))
    (ho : ScaledModerate B.v B.T (fun i => z i - u i)) :
    R.plot.GoodOver B (fun i => ((F i).stream R (x i)).entry (b i) (z i)) := by
  refine Ensemble.good (R.tidy_sWire B x) (fun i => (F i).ensemble R (x i)) b z
    (hi.max (.const _ _ 0)) (ho.max (.const _ _ 0))
    (cheap_of_le hc (fun _ => Nat.cast_nonneg _) (fun i => (h i).number)) ?_
  dsimp only [Festival.ensemble]
  let J := (Σ i, (F i).I)
  exact (Game.good (B := B.comp (Sigma.fst : J → I)) R (fun j => x j.1) (fun j => (F j.1).game j.2)
      (hc.comp Sigma.fst) (fun j => (h j.1).game j.2)
      (fun j => b j.1) (fun j => z j.1) (hi.comp Sigma.fst) (ho.comp Sigma.fst))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
