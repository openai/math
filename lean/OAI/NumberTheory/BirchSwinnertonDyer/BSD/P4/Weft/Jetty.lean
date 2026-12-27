module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Buoy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft.Warp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tier

/-!
# From the tail to the omission band

We have run the twisted recurrence directly into a limit (tail).
Now we see the winding pencil on the omission band by taking a
prefix. First we propose the pencil by bin cuts; then we
check we can attain it as a prefix (at arbitrary invertible argument).
Importantly we also check the tier gain in this winding computation,
so cutting off at the chosen soundings threshold is a quasi-isomorphism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft

open _root_.CategoryTheory CategoryTheory Limits

open Rope Shore Log P5.Delta

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]

open P3.Paired

set_option maxHeartbeats 25000

variable (s : Setting) (r : Soundings)

def index (i : ℤ) := (⌈r.β s.p i⌉ - 1).toNat

lemma rim_level (i) : r.β s.p i = rim (index s r i) := by
  have a : (1 : ℤ) ≤ ⌈r.β s.p i⌉ := by
    exact_mod_cast ((r.one_le s.p i).trans (Int.le_ceil _))
  unfold rim index
  rw [Int.toNat_of_nonneg (by omega), sub_add_cancel, r.ceil_eq]

abbrev chart (i) := march (r.β s.p i)

lemma rim_chart (i n) : chart s r i n = rim (index s r i + n) := by
  rw [chart, march_eq, rim_level]
  unfold rim
  push_cast
  ring

abbrev bridge (T : Cash s ⥤ C) [T.Additive] (i) :
    bundle s T i ⟶ T.obj (thread s r i) :=
  pay s T i rfl (r.β s.p i)

namespace Lamp

variable {s} (b : Lamp s)

abbrev pins (i) : Mark s.k (thread s r i) :=
  b.hem i foot_eq.symm (rim_level s r i)

abbrev patch (i x) :=
  pattern (b.pins r) (terms s r) i x

lemma integral_patch (i x) :
    ∃ f : (sums s r i).pt ⟶ (sums s r i).pt,
      (rat s.R).map f = b.patch r i x := by
  have lane (j) : ∃ f : r.bobbin (s.B.pair s.Y) s.p j ⟶ r.bobbin _ s.p j,
      (rat s.R).map f = (b.pins r j).cut x :=
    b.integral_hem j foot_eq.symm (rim_level s r j) x
  obtain ⟨f,e⟩ := lane (i-1)
  obtain ⟨g,k⟩ := lane i
  refine ⟨(sums s r i).map (sums s r i) f g, ?_⟩
  rw [BinSum.image_map, e, k]
  rfl

variable {r} (h : brisk s r)

/-- Blocks of the constant term. -/
abbrev rest := lullPair (b.pins r) (full s r h)

/-- Differential pencil on the paired terms. -/
def dry := (b.rest h).d (terms s r)

def wet := (full s r h - b.rest h).d (terms s r)

lemma slice (i) : b.dry h i = ∑ x, ∑ y, if y ≤ x then
    b.patch r i x ≫ (full s r h).d (terms s r) i ≫ b.patch r (i+1) y else 0 :=
  lullPair_d ..

lemma total (i) : b.dry h i + b.wet h i = (full s r h).d (terms s r) i := by
  rw [dry, wet, Blocks.sub_d, add_sub_cancel]

end Lamp

/-! ## Realization as prefix -/

variable {s r}

section

variable (h : brisk s r) (T : Cash s ⥤ C) [T.Additive]

private lemma square {i j} (f : load s i ⟶ load s j)
    {g} (eq : f.under = g) {d e : ℝ}
    (lo : g.Allows s.p 0 0) (hi : g.Allows s.p d e) :
    pay s T i rfl d ≫ T.map ((g.band s.p).app lo hi) =
      (float s T).map f ≫ pay s T j rfl e := by
  subst g
  exact (Inlet.map_port T s.hp rfl f lo hi).symm

lemma bridge_inter :
    Inter (falls s T).blocks ((full s r h).map T) (bridge s r T) := by
  refine .of_get fun t i => ?_
  change _ = ((s.B.enter s.hs s.hy).blocks.map (float s T)).get t i ≫ _
  rw [Blocks.map_get, Blocks.map_get, full, Soundings.Runs.wind_get]
  exact square T _ (s.B.enter_get s.hs s.hy t i) _ _

include h in
lemma bridge_gain (i n) :
    ∃ a, pay s T i rfl (chart s r i n) ≫ a =
      (eddy s T).p i ≫ pay s T i rfl (chart s r i (n+1)) := by
  have hi : (s.B.delta s.Y .p i).Allows s.p (chart s r i n) (chart s r i (n+1)) := by
    rw [chart, march_eq, march_eq]
    exact (h .p i s.p _ (le_add_of_nonneg_right (Nat.cast_nonneg n))).mono le_rfl (by
      push_cast
      linarith [r.one_le s.p i, Nat.cast_nonneg (α := ℝ) n])
  have e : eddy s T =
      ((s.B.enter s.hs s.hy).blocks - Blocks.basic _).map (float s T) := by
    rw [Blocks.map_sub, Blocks.map_basic]
    rfl
  rw [e]
  exact ⟨_, square T _ (s.B.enter_delta s.hs s.hy .p i) (seas s .p i s.p s.hp) hi⟩

end

lemma short_period (s : Setting) : 7 * P₀.T < s.k.l := by
  change _ < Real.log s.p
  rw [P₀.T_eq]
  nlinarith [T₀_large, s.large]

namespace Lamp

variable (b : Lamp s) (h : brisk s r) (T : Cash s ⥤ C) [T.Additive] (u : Wheel C)

variable (r) in
lemma twine_bridge (i) : Twine (b.flag T i) ((b.pins r i).map T) (bridge s r T i) :=
  b.twine_pay T i foot_eq.symm (rim_level s r i)

lemma curl_eddy (t : Tag) (i : ℤ) :
    curl (b.flag T i) (b.flag T (t.dst i)) u ((eddy s T).get t i) =
      (b.surge T u).get t i :=
  (b.flow T u t i).curls (by norm_num) (short_period s)

lemma curl_falls (t : Tag) (i : ℤ) :
    curl (b.flag T i) (b.flag T (t.dst i)) u ((falls s T).blocks.get t i) =
      (b.wave T u).blocks.get t i := by
  have w : Twine (b.flag T i) (b.flag T (t.dst i))
      ((Blocks.basic (falls s T).R).get t i) := by
    cases t
    · exact .zero _ _
    · exact .zero _ _
    · exact .zero _ _
    · exact .id _
  have e := b.curl_eddy T u t i
  rw [eddy, surge, Blocks.sub_get, Blocks.sub_get, curl_sub, w.curls] at e
  exact sub_left_inj.mp e

abbrev tiles := spin (b.pins r) (full s r h) T u

lemma cover :
    Cover (b.wave T u).blocks (b.tiles h T u) (bridge s r T) (fun _ => 𝟙 _) where
  onto i _ f g e := ((cancel_epi _).mp e) ▸ rfl
  proj i := Category.comp_id _
  src t i := Category.id_comp _
  inter := .of_get fun t i => by
    rw [tiles, spin_get, ← b.curl_falls]
    exact curl_square u (b.twine_bridge r T i) (b.twine_bridge r T _) ((bridge_inter h T).get t i)

include h in
lemma surge_gain (i n) :
    ∃ a, pay s T i rfl (chart s r i n) ≫ a =
      (b.surge T u).p i ≫ pay s T i rfl (chart s r i (n+1)) := by
  obtain ⟨a,e⟩ := bridge_gain h T i n
  have w (m) := b.twine_pay T i foot_eq.symm (rim_chart s r i m)
  have g := curl_square u (w n) (w (n+1)) e
  have v : curl (b.flag T i) (b.flag T i) u ((eddy s T).p i) = (b.surge T u).p i :=
    b.curl_eddy T u .p i
  rw [v] at g
  exact ⟨_,g⟩

private def tiers (h : brisk s r) (i) :
    TierFilter (bridge s r T i) ((b.surge T u).p i) where
  idx := Unit
  obj n _ := T.obj (parcel s i 0 (chart s r i n))
  π n _ := pay s T i rfl (chart s r i n)
  sep x y e := by
    have hxy : x = y := Inlet.ext T s.hp rfl (march_up _) (fun n => e n ())
    rw [hxy]
  complete x e := by
    obtain ⟨y,g⟩ := Inlet.lift T s.hp rfl (march_up _)
      (fun n => x n ≫ pay s T i rfl (chart s r i n)) (fun n => by
        unfold pay chart
        rw [Category.assoc, Inlet.tr]
        exact e n (n+1) (by omega) ())
    exact ⟨y, fun n _ => g n⟩
  base x y e := e ()
  start x y e _ := by
    have k : bridge s r T i ≫ (b.tiles h T u - Blocks.basic _).p i =
        (b.surge T u).p i ≫ pay s T i rfl (chart s r i 0) :=
      ((b.cover h T u).inter.sub_blocks (Blocks.basic_inter _)).p i
    rw [← k, ← Category.assoc, e, Category.assoc]
  step n _ x y e _ := by
    obtain ⟨a,k⟩ := b.surge_gain h T u i n
    rw [← k, ← Category.assoc, e (), Category.assoc]

/-- Pair at cutoff for this realization. -/
@[instance_reducible]
def dock : Pair C ℤ where
  R i := T.obj (thread s r i)
  blocks := b.tiles h T u
  isDiff := (b.cover h T u).isDiff (b.wave T u).isDiff

def land : b.wave T u ⟶ b.dock h T u :=
  ⟨bridge s r T, (b.cover h T u).inter⟩

variable (r) in
abbrev mats : Sums (fun i => T.obj (thread s r i)) :=
  fun i => (terms s r i).image T

abbrev pier := (b.dock h T u).complex' (mats r T)

lemma pier_d (i) :
    (b.pier h T u).d i (i+1) =
      T.map (b.dry h i) + T.map (b.wet h i) ≫ (u.atX _).rot 1 :=
  ((b.dock h T u).complex'_d (mats r T) i).trans (spin_d ..)

variable (l : Sums (bundle s T))

def landing : (b.wave T u).complex' l ⟶ b.pier h T u :=
  Pair.complexMap' l (mats r T) (b.land h T u)

lemma landing_inr (i) :
    (l i).inr ≫ (b.landing h T u l).f i =
      bridge s r T i ≫ T.map (terms s r i).inr := by
  rw [landing, Pair.complexMap'_f, BinSum.inr_map]
  rfl

instance : QuasiIso (b.landing h T u l) :=
  Cover.quasiIso (b.land h T u) (b.cover h T u) l (mats r T) (b.tiers T u h)

/-! ## Nilpotence at zero -/

private lemma off (i x) :
    block ((b.pins r i).map T) ((b.pins r i).map T)
      (T.map ((full s r h).p i - 𝟙 _)) x x = 0 := by
  have sq : bridge s r T i ≫ T.map ((full s r h).p i - 𝟙 _) =
      (eddy s T).p i ≫ bridge s r T i := by
    rw [T.map_sub, T.map_id]
    exact ((bridge_inter h T).sub_blocks (Blocks.basic_inter _)).p i
  have up : block (b.flag T i) (b.flag T i) ((eddy s T).p i) x x = 0 :=
    (b.flow T (idle C) .p i).cross.off (by norm_num) (short_period s) x
  rw [← cancel_epi (bridge s r T i),
    block_square (b.twine_bridge r T i) (b.twine_bridge r T i) sq, up, zero_comp, comp_zero]

lemma mild (i) :
    ((b.rest h).p i - 𝟙 _ : End (thread s r i)) ^ width s.k = 0 := by
  refine lullPair_nil _ _ _ (fun x => ?_)
  apply (shadow (Cash s)).map_injective
  rw [← block_map, (shadow (Cash s)).map_zero]
  exact b.off h (shadow _) i x

end Lamp

/-! ## Perturbation gains on sub-bands -/

lemma bridge_shrunk (T : Cash s ⥤ C) [T.Additive]
    (a : Soundings) (i) (e : a.β s.p i ≤ r.β s.p i) :
    bridge s r T i ≫ T.map (shrunk s r a i e) = bridge s a T i :=
  Inlet.tr ..

lemma elastic (h : brisk s r) : Elastic s r (full s r h) := by
  intro a t i e hi
  refine ⟨(((Soundings.riff (s.B.pair s.Y)).get t i).band s.p).app
    (seas s t i s.p s.hp) hi, ?_⟩
  let H := shadow (Cash s)
  apply H.map_injective
  rw [← cancel_epi (bridge s r H i), H.map_comp, ← Category.assoc, bridge_shrunk,
    ← Blocks.map_get, Blocks.map_sub, Blocks.map_basic,
    ((bridge_inter h H).sub_blocks (Blocks.basic_inter _)).get]
  change _ = (((s.B.enter s.hs s.hy).blocks.map (float s H)) -
    Blocks.basic _).get t i ≫ _
  rw [← Blocks.map_basic, ← Blocks.map_sub, Blocks.map_get]
  exact square H _ (s.B.enter_delta s.hs s.hy t i) _ _

private lemma lull_comp {ι : Type} {k : Schedule ι}
    {D : Type*} [Category* D] [Preadditive D]
    {X X' Y : D} {l : Mark k X} {m : Mark k X'} (n : Mark k Y)
    {p : X ⟶ X'} (w : Twine l m p) (f : X' ⟶ Y) :
    p ≫ lull m n f = lull l n (p ≫ f) := by
  simp only [lull, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split
  · rw [block, block, Category.assoc p f, w.comm_assoc]
  · exact comp_zero

namespace Lamp

variable (b : Lamp s)

lemma twine_shrunk (a : Soundings) (i) (e : a.β s.p i ≤ r.β s.p i) :
    Twine (b.pins r i) (b.pins a i) (shrunk s r a i e) := by
  intro x
  let H := shadow (Cash s)
  apply H.map_injective
  rw [← cancel_epi (bridge s r H i), H.map_comp, H.map_comp]
  change _ ≫ ((b.pins r i).map H).cut x ≫ _ = _
  rw [← (b.twine_bridge r H i).comm_assoc, bridge_shrunk, ← Category.assoc
    (bridge s r H i), bridge_shrunk]
  exact (b.twine_bridge a H i).comm x

lemma elastic₀ (h : brisk s r) :
    Elastic s r (Blocks.ofD (terms s r) (b.dry h)) := by
  rw [dry, Blocks.ofD_d]
  intro a t i e hi
  obtain ⟨g,w⟩ := elastic h a t i e hi
  have v : Twine (b.pins r i) (b.pins r (t.dst i))
      ((Blocks.basic _).get t i) := by
    cases t
    · exact .zero _ _
    · exact .zero _ _
    · exact .zero _ _
    · exact .id _
  refine ⟨lull (b.pins a i) (b.pins r (t.dst i)) g, ?_⟩
  rw [lull_comp _ (b.twine_shrunk a i e), w, Blocks.sub_get, lull_sub, v.lulls,
    Blocks.sub_get, rest, lullPair_get]

end Lamp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weft
