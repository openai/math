module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Narrow.Glyph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Swatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tiling.Saturate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodBridge.GoodSub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ShortPull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.Probability.Langlands.ConvolutionPower

/-!
# Recut limit from finite slots, and finite tensor widening

`Rolled`: Wide finite slots. Pass these to the limit, deduce exact glyph
solutions with tiled presentation, and pull back (`Rolled.print`).
Build slots by tensor powers of Sheltered input, using slope LLN (`rolled`).
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Narrow

open Tiling Law Recut Filter _root_.Topology

variable {R S : Arith} {ι κ : Type} [Fintype ι]

/-- Finite-width input: arbitrarily accurate torsion solutions presented
as quotients of a slot with small kernel. -/
def Rolled (r : R.Radix) (p : κ → Twin R ι) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ k : ℕ, 0 < k →
    ∃ (n : ℕ) (W : R.N) (Z : R.C) (x : ι → Mor Z Z), IsTorsion Z ∧
      (∀ i, (p i).cost x ≤ δ) ∧ k ∣ n+1 ∧
      len _ W ≤ δ ∧ (n+1:ℝ) * len _ W = 1 ∧
      ∃ (J : R.Bundle) (f : Mor J.obj (r.slot (n+1) W))
        (g : Mor (r.slot (n+1) W) Z), ShortExactA f g ∧ J.dAbs 0 ≤ δ

structure Stage (r : R.Radix) (p : κ → Twin R ι) (δ : ℝ) where
  Z : R.C
  tors : IsTorsion Z
  x : ι → Mor Z Z
  cost i : (p i).cost x ≤ δ
  n : ℕ
  W : R.N
  width : len _ W ≤ δ
  len : len R.N (many (n+1) W) = 1
  K : R.Bundle
  small : K.dAbs 0 ≤ δ
  f : Mor K.obj (r.slot 1 (many (n+1) W))
  q : Mor (r.slot 1 (many (n+1) W)) Z
  seq : ShortExactA f q
  side : Mor (R.nObj (many n W)) K.obj
  cap : Mor (R.nObj (many n W)) ((key r).src.obj ⊗ₒ R.nObj (many (n+1) W))
  mono : side.Monic
  joint : cap ≫ₐ (key r).pulse (R.nObj.map (Shelf.jog (n+1) W)) = side ≫ₐ f

attribute [instance] Stage.tors

variable {r : R.Radix} {p : κ → Twin R ι}

theorem Rolled.stage [Coherent R] (h : Rolled r p) {δ : ℝ} (hd : 0 < δ)
    (k : ℕ) (hk : 0 < k) : ∃ s : Stage r p δ, k ∣ s.n+1 := by
  obtain ⟨n,W,Z,x,t,c,d,b,l,J,j,z,jz,hJ⟩ := h δ hd k hk
  obtain ⟨y,g,e,u⟩ := slots r zero_le_one n (mul_one _) W
  obtain ⟨K,a,b',f,h⟩ := e.exists_pull j
  let U := R.ofN (many n W)
  have : IsBundle K := IsBundle.of_exact h.top
  let L := Bundle.of K
  refine ⟨⟨Z,t,x,c,n,W,b,by rwa [len_many,Nat.cast_succ],L,?_,f,_,h.short jz,
    a,R.nObj.map (clip n W) ≫ₐ (tLUnit _).inv,h.top.monic,?_⟩,d⟩
  · refine le_trans (U.dAbs_short L J h.top 0) ?_
    rwa [U.neutral_iff_dAbs.mp (R.neutral_ofN _),zero_add]
  · erw [key_pulse,Mor.seq_assoc,IsoA.inv_hom_seq,h.left]
    exact (u _ (fun _ => Shelf.jog_next _ _ rfl)).symm

variable {I : Type} {U : UFrame I} {l : Passage U (fun _ => R) S} {m : Map R S}

section

variable (d : Diagonal l m) {g : GoodModel l}
  {X Y : I → R.C} {V W : S.C} (a : GoodBridge g X V)

private lemma mor_sum (b : GoodBridge g Y W) {J : Type} (s : Finset J)
    (f : J → ∀ i, Mor (X i) (Y i)) :
    a.mor b (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, a.mor b (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GoodBridge.mor_zero]
  | insert j s h ih =>
    simp only [Finset.sum_insert h,GoodBridge.mor_add,ih]

private lemma mor_draw (G : Glyph R ι) (x : ∀ i, ι → Mor (X i) (X i)) :
    (((d.bridge G.src).good g).tensor a).mor (((d.bridge G.tgt).good g).tensor a)
        (fun i => G.draw (x i)) =
      (G.map m).draw (fun j => a.mor a (fun i => x i j)) := by
  unfold Glyph.draw
  erw [mor_sum _ _ _ (fun j i => G.col j ⊗ₐ Ink.adjoin (x i) j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [GoodBridge.mor_tMap,Bridge.good_mor,d.mor]
  cases j with
  | none => simp only [Ink.adjoin,GoodBridge.mor_aid]; rfl
  | some _ => rfl

include d in
private lemma tendsto_mass (h : a.Tor) (G : Glyph R ι) (x : ∀ i, ι → Mor (X i) (X i)) :
    Tendsto (fun i => G.mass (x i)) U.f
      (𝓝 ((G.map m).mass (fun j => a.mor a (fun i => x i j)))) := by
  have hs := h.tensor_left ((d.bridge G.src).good g)
  have ht := h.tensor_left ((d.bridge G.tgt).good g)
  unfold Glyph.mass
  erw [← mor_draw d,← hs.sub_range ht]
  exact GoodBridge.tendsto_deg_sub _ (ht.good _)

include d in
private lemma tendsto_cost (h : a.Tor) (t : Twin R ι) (x : ∀ i, ι → Mor (X i) (X i)) :
    Tendsto (fun i => t.cost (x i)) U.f
      (𝓝 ((t.map m).cost (fun j => a.mor a (fun i => x i j)))) :=
  ((tendsto_mass d a h t.front x).sub (tendsto_mass d a h t.back x)).abs

end

namespace Stage

variable {δ : ℝ} (s : Stage r p δ)

abbrev V := many (s.n+1) s.W
abbrev M := many s.n s.W
abbrev C : R.C := (key r).src.obj ⊗ₒ R.nObj s.V

lemma lenM : Langlands.len _ s.M = 1 - Langlands.len _ s.W := by
  rw [M,len_many, ← s.len,len_many,Nat.cast_succ]
  ring

lemma cap_mono : s.cap.Monic := Mor.Monic.of_seq (s.joint.symm ▸ (s.mono.seq s.seq.monic))

variable [R.Compatible]

omit [R.Compatible] in
lemma rkK : R.rk s.K.obj = 1 := by
  have h := R.rk_exact s.seq
  rw [IsTorsion.rk_eq s.Z,Radix.rk_slot,s.len,add_zero] at h
  exact h.symm

lemma degK : |R.deg s.K.obj| ≤ δ := by
  simpa [Bundle.deg] using (s.K.abs_le_dAbs 0).trans s.small

lemma degZ : |R.deg s.Z - 1| ≤ δ := by
  have h := R.deg_exact s.seq
  rw [Radix.deg_slot,s.len,mul_one] at h
  rw [abs_sub_comm,h,add_sub_cancel_right]
  exact s.degK

end Stage

private lemma vanish {d x : I → ℝ} {a : ℝ}
    (hd : Tendsto d U.f (𝓝 0)) (hx : ∀ i, |x i| ≤ d i)
    (h : Tendsto x U.f (𝓝 a)) : a = 0 :=
  abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' h.abs hd hx)

private lemma iso_lim {d : I → ℝ} (hd : Tendsto d U.f (𝓝 0))
    {g : GoodModel l} {X Y : I → R.C} {V W : S.C}
    (a : GoodBridge g X V) (b : GoodBridge g Y W)
    {f : ∀ i, Mor (X i) (Y i)} (hm : ∀ i, (f i).Monic)
    (hr : ∀ i, |R.rk (Y i) - R.rk (X i)| ≤ d i)
    (he : ∀ i, |R.deg (Y i) - R.deg (X i)| ≤ d i) :
    (a.mor b f).IsIso := by
  let z := a.mor b f
  have m : z.Monic := a.mor_monic b (Eventually.of_forall hm)
  have zn : ShortExactA z z.range.proj := ⟨m,z.exact_range,z.range.proj_epic⟩
  have r := sub_eq_zero.mp (vanish hd hr (b.rank.sub a.rank))
  have e := sub_eq_zero.mp (vanish hd he (b.deg.sub a.deg))
  rw [S.rk_exact zn] at r
  rw [S.deg_exact zn] at e
  have : IsTorsion z.range.quot := S.rk_eq_zero.mp (by simpa using r)
  exact m.isIso (zn.exact.epic_iff.mpr ((S.deg_eq_zero.mp (by simpa using e)).eq_to _))

namespace Stage

variable {δ : ℝ} (s : Stage r p δ)

lemma shortK : |R.rk s.K.obj - R.rk (R.nObj s.M)| ≤ δ := by
  rw [s.rkK,rk_nObj,s.lenM,sub_sub_cancel,abs_of_nonneg ((Langlands.len _).nonneg _)]
  exact s.width

lemma netK [Compatible R] : |R.deg s.K.obj - R.deg (R.nObj s.M)| ≤ δ := by
  rw [(R.neutralObj_nObj _).deg,sub_zero]
  exact s.degK

lemma shortC : |R.rk s.C - R.rk (R.nObj s.M)| ≤ δ := by
  erw [R.rk_iso (tLUnit (R.nObj s.V)),rk_nObj,s.len,← s.rkK]
  exact s.shortK

lemma netC : |R.deg s.C - R.deg (R.nObj s.M)| ≤ δ := by
  erw [R.deg_iso (tLUnit (R.nObj s.V)),(R.neutralObj_nObj _).deg,
    (R.neutralObj_nObj _).deg,sub_zero,abs_zero]
  exact ((Langlands.len _).nonneg _).trans s.width

end Stage

private lemma complete_face {A : Ac.{0}} [Abel A] {V W X Y Z : A} {s : Mor V W}
    {t : Mor V X} {f : Mor X Y} {g : Mor W Y} {h : Mor Y Z}
    (hs : s.IsIso) (ht : t.IsIso) (e : ShortExactA f h) (j : s ≫ₐ g = t ≫ₐ f) :
    ShortExactA g h := by
  refine e.of_iso (ht.iso.symm.trans hs.iso) (.refl _) (.refl _) ?_ (by simp)
  change f ≫ₐ aid _ = (ht.iso.inv ≫ₐ s) ≫ₐ g
  erw [Mor.seq_assoc,j,Mor.seq_aid]
  exact (ht.iso.inv_hom_seq f).symm

theorem gather [Compatible R] (d : Diagonal l m) (g : GoodModel l)
    (δ : I → ℝ) (hd : Tendsto δ U.f (𝓝 0)) (s : ∀ i, Stage r p (δ i))
    (div : ∀ k : ℕ, 0 < k → ∀ᶠ i in U.f, k ∣ (s i).n+1) :
    Print ((key r).map m) (fun j => (p j).map m) := by
  let D : Shelf.Drum U (fun _ => R.N) :=
    ⟨_,_,div,1,Eventually.of_forall fun i => (s i).len.le⟩
  let V : NSeq U (fun _ => R) := D.obj
  let M : NSeq U (fun _ => R) := ⟨fun i => (s i).M,1,
    Eventually.of_forall fun i => (s i).lenM.le.trans (sub_le_self _ ((len _).nonneg _))⟩
  have ui : UI U (fun i => (s i).K) := by
    refine UI.of_escape ⟨1, Eventually.of_forall fun i =>
      ((s i).K.rank_eq_rk.trans (s i).rkK).le⟩ fun ε he => ⟨0,?_⟩
    filter_upwards [hd.eventually_le_const he] with i hi
    simpa [Bundle.escape,Bundle.dAbs] using (s i).small.trans hi
  let A := d.bridge (key r).src
  let B := d.bridge (key r).tgt
  let v := l.bridge (NSeq.ui V)
  have z : Good U (fun i => (s i).Z) :=
    ⟨_,_,ui,(B.tensor v).ui,Eventually.of_forall fun i => ⟨_,_,(s i).seq⟩⟩
  let c := (A.good g).tensor (v.good g)
  let y := (B.good g).tensor (v.good g)
  let k := (l.bridge ui).good g
  let u := (l.bridge (NSeq.ui M)).good g
  let t := g.bridge z
  refine ⟨_,fun j => t.mor t (fun i => (s i).x j),⟨l.neutralAF V,
      l.neutralAF.map D.spin,D.tiles₂_spin (soft l),y.mor t (fun i => (s i).q),?_⟩,
    sub_eq_zero.mp (vanish hd (fun i => (s i).degZ) (t.deg.sub tendsto_const_nhds)),
    fun j => ?_⟩
  · refine complete_face
      (iso_lim hd u c (fun i => (s i).cap_mono) (fun i => (s i).shortC) (fun i => (s i).netC))
      (iso_lim hd u k (fun i => (s i).mono) (fun i => (s i).shortK) (fun i => (s i).netK))
      (k.mor_short y t (Eventually.of_forall fun i => (s i).seq)) ?_
    let w (i) := R.nObj.map (Shelf.jog ((s i).n+1) (s i).W)
    have spin : (v.good g).mor (v.good g) w = S.nObj.map (l.neutralAF.map D.spin) :=
      (v.good_mor v g w).trans (l.mor_neutral D.spin)
    unfold Glyph.pulse
    erw [← spin,← mor_draw d _ _ (fun i _ => w i),← u.mor_seq c y,← u.mor_seq k y]
    exact u.mor_congr y (Eventually.of_forall fun i => (s i).joint)
  · have h : t.Tor := Eventually.of_forall fun i => (s i).tors
    exact le_antisymm (le_of_tendsto_of_tendsto'
      (tendsto_cost d t h _ _) hd (fun i => (s i).cost j)) (abs_nonneg _)

theorem Rolled.print [Finite κ] [Rich R] [DiagRet R]
    [LimitsAPI] [DiagonalAPI] [GoodModelAPI]
    (h : Rolled r p) : Print (key r) p := by
  let U := UFrame.omega
  obtain ⟨S,_,_,l,_,_,_⟩ := LimitsAPI.trim U (fun _ => R)
  obtain ⟨_,⟨d⟩⟩ := DiagonalAPI.diag l.pass
  obtain ⟨g⟩ := GoodModelAPI.model l.pass
  let δ (i : ℕ) : ℝ := 1/(i+1:ℝ)
  have hd : Tendsto δ U.f (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left UFrame.omega_le_atTop
  choose s hs using fun i : ℕ => h.stage (show 0 < δ i by unfold δ; positivity)
    i.factorial (Nat.factorial_pos _)
  exact Print.pull (DiagRet.ret d) (gather d g δ hd s (fun k hk =>
    ((eventually_ge_atTop k).filter_mono UFrame.omega_le_atTop).mono fun i hi =>
      (Nat.dvd_factorial hk hi).trans (hs i)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Narrow

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Narrow

open Probability.Langlands

open _root_.MeasureTheory Filter _root_.Topology

variable {R : Arith}

/-- Compose a short exact sequence with a second extension carrying
a section on the quotient. -/
private lemma stack {A : Ac.{0}} [Abel A] {V W X Y Z : A}
    {a : Mor V W} {b : Mor W X} {c : Mor X Y} {d : Mor X Z}
    (e : ShortExactA b c) (h : ShortExactA a (b ≫ₐ d)) :
    ShortExactA (a ≫ₐ b) (bip.lift c d) where
  monic := h.monic.seq e.monic
  exact x := by
    constructor
    · intro k
      obtain ⟨w,rfl⟩ := (e.exact _).mp (by simpa using congrArg (bip.fst.act ·) k)
      obtain ⟨v,rfl⟩ := (h.exact _).mp (by simpa using congrArg (bip.snd.act ·) k)
      exact ⟨v,Mor.seq_apply ..⟩
    · rintro ⟨v,rfl⟩
      have k := (h.exact _).mpr ⟨v,rfl⟩
      have u := (e.exact _).mpr ⟨a v,rfl⟩
      simpa [u] using k
  epic z := by
    obtain ⟨x,hx⟩ := e.epic (bip.fst.act z)
    obtain ⟨w,hw⟩ := h.epic (bip.snd.act z - d x)
    rw [Mor.seq_apply] at hw
    have u := (e.exact _).mpr ⟨w,rfl⟩
    exact ⟨b w + x,bip.el_ext (by simp [hx,u]) (by simp [hw])⟩

private lemma splice {A B C D T U : R.C}
    [IsBundle B] [IsBundle D] [IsTorsion T] [IsTorsion U]
    {a : Mor A B} {b : Mor B T} {c : Mor C D} {d : Mor D U}
    (h : ShortExactA a b) (g : ShortExactA c d) (z : IsZeroA (T ⊗ₒ U)) :
    ∃ (f : Mor (A ⊗ₒ C) (B ⊗ₒ D))
      (p : Mor (B ⊗ₒ D) (bip (B ⊗ₒ U) (T ⊗ₒ D))), ShortExactA f p := by
  have : IsBundle C := IsBundle.of_monic g.monic
  have e : (T ◁ₐ c).Epic :=
    (R.rightExact_left T g.exact g.epic).1.epic_iff.mpr (z.eq_to _)
  have m := (monic_iff_epic_of_deg_eq _ (by simp [R.rk_exact g])).mpr e
  refine ⟨_,_,stack (d := b ▷ₐ D) (a := a ▷ₐ C) (R.exact_left B g) ?_⟩
  refine (R.exact_right C h).of_iso (.refl _) (.refl _) ((m.isIso e).iso) ?_ ?_
  · change a ▷ₐ C ≫ₐ aid _ = aid _ ≫ₐ a ▷ₐ C
    simp
  · change b ▷ₐ C ≫ₐ T ◁ₐ c = aid _ ≫ₐ B ◁ₐ c ≫ₐ b ▷ₐ D
    rw [Mor.aid_seq,wl_seq_wr,wr_seq_wl]

private lemma shiftGoal {A : Ac.{0}} [Abel A] {B C D C' D' : A}
    {f : Mor B C} {p : Mor C D} (h : ShortExactA f p) (i : IsoA C C') (j : IsoA D D') :
    ∃ (u : Mor B C') (v : Mor C' D'), ShortExactA u v :=
  ⟨f ≫ₐ i.hom, i.inv ≫ₐ p ≫ₐ j.hom,h.of_iso (.refl _) i j (by simp) (by simp)⟩

private def shuffle (X T V : R.C) :
    IsoA (X ⊗ₒ T ⊗ₒ V) (T ⊗ₒ V ⊗ₒ X) :=
  (tBraid ..).trans (tAssoc ..)

def span (T : R.C) (K : R.Bundle) (B : R.N) : Prop :=
  ∃ (V : R.Bundle) (f : Mor K.obj (R.nObj B))
    (p : Mor (R.nObj B) (T ⊗ₒ V.obj)), ShortExactA f p

section
variable [R.Compatible] {T : R.C} [IsTorsion T] {A C : R.Bundle} {B D : R.N}

lemma span_tensor (z : IsZeroA (T ⊗ₒ T)) (h : span T A B) (g : span T C D) :
    span T (A.tensor C) (B ⊗ₒ D) := by
  obtain ⟨V,_,_,h⟩ := h
  obtain ⟨W,_,_,g⟩ := g
  -- ((TV) (TW))→(TVT)W → ((T(TV))W)
  have z₂ := ((tRight V.obj).map_isZero z).of_iso (tAssoc T T V.obj).symm
  have z₃ := (tRight W.obj).map_isZero (z₂.of_iso (tBraid (T ⊗ₒ V.obj) T))
  obtain ⟨_,_,s⟩ := splice h g (z₃.of_iso (tAssoc ..).symm)
  exact ⟨(W.tensor (R.ofN B)).bip (V.tensor (R.ofN D)),
    shiftGoal s (.refl _) ((bip.iso (shuffle ..) (tAssoc ..)).trans
      ((tLeft T).bipIso ..).symm)⟩

lemma span_power (z : IsZeroA (T ⊗ₒ T)) (h : span T A B) (n : ℕ) (hn : 0 < n) :
    ∃ (C : R.Bundle) (D : R.N), span T C D ∧
      C.slope = convPower A.slope n ∧ len _ D = len _ B ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases g : 0 < n
    · obtain ⟨C,D,q,f,l⟩ := ih g
      exact ⟨_,_,span_tensor z q h,
        by rw [Compatible.convolution,f,convPower_succ],
        by rw [len_tObj,l,pow_succ]⟩
    · obtain rfl : n = 0 := by omega
      exact ⟨_,_,h,by rw [convPower_succ,convPower,Measure.dirac_zero_conv],by simp⟩

end

lemma begin_span [AllLengths R.N] {T : R.C} [IsTorsion T]
    (h : Sheltered T) (t : R.deg T = 1) :
    ∃ (K : R.Bundle) (B : R.N) (n : ℕ), span T K B ∧ 0 < n ∧
      K.rank = n ∧ K.deg = -1 ∧ len _ B = n := by
  obtain ⟨W,p,e⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt (len _ W)
  have np : (0 : ℝ) < n := lt_of_le_of_lt ((len _).nonneg _) hn
  obtain ⟨P,hP⟩ := AllLengths.exists_len (C := R.N) _ (sub_nonneg.mpr hn.le)
  let B := bip W P
  have l : len _ B = n := by simp [B,hP]
  let f : Mor (R.nObj B) T := R.nObj.map bip.fst ≫ₐ p
  have s : ShortExactA f.ker.incl f :=
    ⟨f.ker.incl_monic,f.exact_ker,(R.exact_nObj.map_epic (fun x => ⟨bip.inl.act x,by simp⟩)).seq e⟩
  refine ⟨.of f.ker.obj,B,n,⟨R.unit,shiftGoal s (.refl _) (tRUnit _).symm⟩,
    by exact_mod_cast np,?_,?_,l⟩
  · have a := R.rk_exact s
    rw [rk_nObj,l,IsTorsion.rk_eq T,add_zero] at a
    exact a.symm
  · change R.deg _ = _
    have a := R.deg_exact s
    rw [(R.neutralObj_nObj _).deg,t] at a
    exact eq_neg_of_add_eq_zero_left a.symm

variable [Rich R] [DeviationAPI] (r : R.Radix)

omit [DeviationAPI] in
private lemma pitch_abs {t : ℝ} (A : R.Bundle) (h : Pitch t A.obj) :
    A.dAbs t = 0 := by
  have hp : A.dPlus t = 0 := by rw [← A.call_eq,R.call_eq_zero_iff]; exact h.le
  simp only [Bundle.dAbs,Bundle.dNeg,hp,A.rank_eq_rk,Bundle.deg,h.deg]
  ring

private lemma pow_large {T : R.C} [IsTorsion T]
    (h : Sheltered T) (t : R.deg T = 1) (z : IsZeroA (T ⊗ₒ T))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∃ (C : R.Bundle) (D : R.N), span T C D ∧
      0 < len _ D ∧ C.dAbs (-b) ≤ δ * (b * len _ D) := by
  obtain ⟨K,B,n,s,np,hK,dK,l⟩ := begin_span h t
  have mass : K.slope.real Set.univ = n :=
    K.hn.law_real_univ.trans ((Sb.rk_top _).trans hK)
  have neg : (∫ x, x ∂K.slope) = K.slope.real Set.univ * (-1/n) := by
    rw [mass,mul_div_cancel₀ _ (by positivity)]
    refine K.degree.mean_hn.trans ?_
    simpa [Degree.total] using dK
  have law := lln_convPower K.degree.hn_l1 _ neg (by rw [mass]; positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (law.eventually_le_const (show (0:ℝ) < δ / n by positivity))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with b hb bp
  obtain ⟨C,D,w,c,u⟩ := span_power z s (b*n) (by positivity)
  specialize hN (b*n) (le_trans hb (Nat.le_mul_of_pos_right _ np))
  refine ⟨C,D,w, by rw [u,l]; positivity,?_⟩
  have a : (b:ℝ)*n*(-1/n) = -b := by field_simp
  rw [mass, Nat.cast_mul, a,div_le_iff₀ (by positivity)] at hN
  rw [C.dAbs_integral,c,u,l]
  exact hN.trans (by apply le_of_eq; field_simp)

private lemma spread {T : R.C} [IsTorsion T]
    (h : Sheltered T) (t : R.deg T = 1) (z : IsZeroA (T ⊗ₒ T))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∃ (W : R.N) (V J : R.Bundle)
      (f : Mor J.obj (r.slot b W)) (q : Mor (r.slot b W) (T ⊗ₒ V.obj)),
      ShortExactA f q ∧ J.dAbs 0 ≤ δ ∧ (b:ℝ) * len _ W = 1 ∧
      R.rk V.obj ≤ 1+δ := by
  filter_upwards [eventually_gt_atTop (0:ℕ), pow_large h t z hd] with b bp g
  obtain ⟨C,D,⟨U,_,_,s⟩,l,c⟩ := g
  obtain ⟨P,e⟩ := AllLengths.exists_len (C := R.N) (b * len _ D)⁻¹ (by positivity)
  let W := P ⊗ₒ D
  have w : b * len _ W = 1 := by
    rw [len_tObj,e]
    field_simp
  let A := (r.v.lineBundle b).tensor (R.ofN P)
  have k : A.rank = (b * len _ D)⁻¹ :=
    A.rank_eq_rk.trans ((r.rk_slot b P).trans e)
  have a : A.dAbs b = 0 := pitch_abs _ (r.pitch_slot _ P)
  let J := A.tensor C
  let V := U.tensor A
  have small : J.dAbs 0 ≤ δ := by
    have h := A.dAbs_tensor_le C b (-b:ℝ)
    rw [add_neg_cancel,a,mul_zero,zero_add,k] at h
    exact h.trans ((inv_mul_le_iff₀ (by positivity)).mpr ((mul_comm δ _).symm ▸ c))
  have SES : ∃ (f : Mor J.obj (r.slot b W)) (q : Mor (r.slot b W) (T ⊗ₒ V.obj)),
      ShortExactA f q :=
    shiftGoal (R.exact_left A.obj s) (tAssoc _ _ _) (shuffle ..)
  obtain ⟨f,q,n⟩ := SES
  refine ⟨W,V,J,f,q,n,small,w,?_⟩
  have d : |R.deg J.obj| ≤ δ := by
    simpa [Bundle.deg] using (J.abs_le_dAbs 0).trans small
  have u := R.deg_exact n
  rw [r.deg_slot,mul_comm _ (b:ℝ),w,R.deg_tensor_right,t,IsTorsion.rk_eq T] at u
  linarith [neg_le_abs (R.deg J.obj)]

lemma rolled {ι κ : Type} [Fintype ι] (p : κ → Twin R ι)
    (h : Shelter p) : Rolled r p := by
  intro δ hd k kp
  obtain ⟨T,x,t,d,h,z,u⟩ := h (δ/(1+δ)) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((spread r h d z hd).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/δ))))
  obtain ⟨n,e⟩ : ∃ n : ℕ, n+1 = (N+1)*k := by
    have : 0 < (N+1)*k := by positivity
    exact ⟨(N+1)*k - 1,by omega⟩
  specialize hN (n+1) (by rw [e]; exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ kp))
  rw [Nat.cast_succ] at hN
  obtain ⟨⟨W,V,J,f,q,s,m,l,a⟩,b⟩ := hN
  refine ⟨n,W,T ⊗ₒ V.obj,post (tRight V.obj) x,inferInstance,fun i => ?_,
    by rw [e]; exact dvd_mul_left .., ?_, l, J, f,q,s,m⟩
  · rw [Twin.tensor]
    exact (mul_le_mul (u i) a (R.rk_nonneg _) (by positivity)).trans
      (div_mul_cancel₀ _ (by positivity)).le
  · exact le_of_mul_le_mul_left (l.le.trans ((div_le_iff₀ hd).mp b)) (by positivity)

theorem proof [LimitsAPI] [DiagonalAPI] [GoodModelAPI] [TileAPI] : NarrowAPI :=
  narrow (fun _ _ _ r _ _ _ _ p h => (rolled r p h).print)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Narrow
