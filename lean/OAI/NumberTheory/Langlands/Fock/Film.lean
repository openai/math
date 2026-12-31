module

public import OAI.NumberTheory.Langlands.Fock.Screen
import OAI.NumberTheory.Langlands.Fock.Rail.RailTensor
import OAI.NumberTheory.Langlands.Fock.Trail
import Mathlib.Tactic.Choose

/-!
Final sequence passage.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

section Flashes
open Filter

variable {I : ℕ → Type}

private def Ray (e : ∀ n, I n ↪ Grade) : Prop :=
  ∀ a, weightSeq (fun n => flash (e n) a) = a

private lemma decent_flash (e : ∀ n, I n ↪ Grade) (a) :
    Decent (fun n => flash (e n) a) :=
  .bounded |a| (fun n => flash_bound (e n) a)

private lemma Ray.value {e : ∀ n, I n ↪ Grade} (r : Ray e) (x : Table) (a)
    (h : ∀ n, x n = flash (e n) a) :
    weightSeq x = a :=
  (weightSeq.eq (y := fun n => flash (e n) a) h).trans (r a)

private lemma ray {J : Type} {e : J ↪ Grade} (p : weight.Pulse e)
    (g : ∀ n, I n ↪ J) (h : ∀ j, ∀ᶠ n in atTop, j ∈ Set.range (g n)) :
    Ray (fun n => (g n).trans e) := by
  intro a
  apply weightSeq.pulse p
  · intro j
    refine (h j).mono ?_
    rintro n ⟨i,rfl⟩
    exact flash_on ((g n).trans e) a i
  · intro u k n
    exact flash_off (fun ⟨i,h⟩ => k ⟨g n i,h⟩) a

private lemma reach (i) : ∀ᶠ n in atTop, i ∈ Set.range (ltLane n) :=
  (eventually_gt_atTop i).mono (fun _ h => ⟨⟨_,h⟩,rfl⟩)

private lemma left_ray : Ray rayL := ray weight.left ltLane reach
private lemma right_ray : Ray rayR := ray weight.right ltLane reach
private lemma pair_ray : Ray rayB := by
  apply ray weight.both (fun n => (ltLane n).prodMap (ltLane n))
  rintro ⟨i,j⟩
  refine ((reach i).and (reach j)).mono ?_
  rintro n ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
  exact ⟨(x,y),rfl⟩

private lemma decent_spike : Decent (fun _ => spike ∅ 1) :=
  .bounded 1 (fun _ u => by by_cases h : u = ∅ <;> simp [spike,h])

private lemma value_spike (x : Table) (h : ∀ n, x n = spike ∅ 1) : weightSeq x = 1 :=
  weightSeq.vacuum 1 (fun n => by rw [h, spike_here]) (fun _ ne _ => by rw [h, spike_there ne])

end Flashes

variable {E D : Ac.{0}} [Abel E] [Abel D] {σ : Type} {U : Duo E D σ}

namespace Film

open CategoryTheory.Langlands

variable {C M : ℕ → Ac.{0}} [∀ n, Abel (C n)] [∀ n, Abel (M n)] [∀ n, Tensor (C n)]
  (s : ∀ n, Screen (C n) (M n) U n)

@[instance_reducible] private def r := Span.rail (fun n => (s n).valid.span)
private abbrev t : Trail M := ⟨_, fun n => (s n).valid.bill⟩
private abbrev m := (t s).rail
private abbrev W (n) := (s n).p.w

local instance : (r s).Closed where
  prod X Y := (r s).of_eq (((r s).decent X).conv ((r s).decent Y))
    (fun n => (s n).valid.prod (X.1 n) (Y.1 n))
  unit := (r s).of_eq decent_spike (fun n => (s n).valid.unit)

private lemma fits : (r s).FitsBack (m s) (W s) where
  see X := (r s).of_eq ((t s).rank_ok X) (fun n => (s n).valid.see (X.1 n))
  act X Y := (m s).of_le (((r s).decent X).conv ((t s).mass_ok Y))
    (fun n => (s n).valid.mass (X.1 n) (Y.1 n))

attribute [local instance] Rail.tensor

private abbrev R := (r s).table (r s).gauge
private abbrev back := (r s).back (m s) (W s) (fits s)

private lemma scales (X) :
    (t s).belt.Scales (t s).belt ((back s).act.left X) (weightSeq (R s X)) where
  deg Y := weightSeq.conv_eq (x := (t s).deg ((back s).act X Y))
    ((r s).decent X) ((t s).deg_ok Y) (fun n => (s n).valid.deg (X.1 n) (Y.1 n))
  mass_le Y := weightSeq.conv_le ((t s).mass_ok ((back s).act X Y))
    ((r s).decent X) ((t s).mass_ok Y) (fun n => (s n).valid.mass (X.1 n) (Y.1 n))
  hi h n := (s n).valid.hi (X.1 n) (h n)
  lo h n := (s n).valid.lo (X.1 n) (h n)

private abbrev hall : Auditorium (r s).cat (m s).cat where
  w := back s
  good := (r s).good _ _ _ (fun n => (s n).valid.good)
  r := (r s).length (fun n => (s n).valid.span) (r s).decent
  m := (t s).length
  r_unit := value_spike (R s (tUnit _)) (fun n => (s n).valid.unit)
  r_mul X Y := weightSeq.conv_eq (x := R s (X ⊗ₒ Y)) ((r s).decent X) ((r s).decent Y)
    (fun n => (s n).valid.prod (X.1 n) (Y.1 n))
  r_see X := weightSeq.eq (x := R s ((back s).see X)) (y := (t s).rank X)
    (fun n => (s n).valid.see (X.1 n))
  b := (t s).belt
  valid := (t s).valid
  scales := scales s

private abbrev glyph (f : σ → ℝ) := (m s).table (fun n => (s n).p.read f)

private abbrev read : (σ → ℝ) →ₗ[ℝ] ((m s).cat → ℝ) where
  toFun f X := weightSeq (glyph s f X)
  map_add' f g := by
    funext X
    rw [Pi.add_apply, ← map_add]
    refine weightSeq.eq (fun n => ?_)
    exact congrFun (map_add (s n).p.read f g) _
  map_smul' a f := by
    funext X
    rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    exact weightSeq.eq (fun n => congrFun (map_smul (s n).p.read a f) _)

private lemma glyph_ok {f k} (h : U.Good f k) (X) : Decent (glyph s f X) :=
  (((t s).mass_ok X).const_mul k).of_abs_le (fun n => (s n).valid.bound h (X.1 n))

private lemma leftFits : (r s).Fits (fun n => (s n).left) :=
  fun X => (r s).of_eq (decent_flash rayL (U.rankE X)) (fun n => (s n).rank X)

section

variable {I : ℕ → Type} {e : ∀ n, I n ↪ Grade} {F : ∀ n, AF D (M n)}
  (b : ∀ n, (s n).p.Beam U (e n) (F n)) (j : Ray e)
include b

private lemma beamFits : (m s).Fits F :=
  fun X => (m s).of_le (decent_flash e (U.belt.mass X)) (fun n => (b n).mass X)

private abbrev aim := (m s).functor F (beamFits s b)

private lemma aimExact : (aim s b).Exact :=
  (m s).exact _ (fun n => (b n).exact)

include j

private lemma aimRank (X) : (hall s).m (aim s b X) = U.rankT X :=
  j.value ((t s).rank (aim s b X)) _ (fun n => (b n).rank X)

private lemma aimScales : U.belt.Scales (hall s).b (aim s b) 1 where
  deg X := (j.value ((t s).deg (aim s b X)) _ (fun n => (b n).deg X)).trans (one_mul _).symm
  mass_le X := (weightSeq.mono ((t s).mass_ok (aim s b X)) (decent_flash e (U.belt.mass X))
    (fun n => (b n).mass X)).trans_eq ((j _).trans (one_mul _).symm)
  hi h n := (b n).hi h
  lo h n := (b n).lo h

private lemma aimRead {f k} (h : U.Good f k) (X) : read s f (aim s b X) = f (U.mark X) :=
  j.value (glyph s f (aim s b X)) _ (fun n => (b n).read h X)

end

private abbrev L := (r s).functor _ (leftFits s)

private def duet : Duet U (hall s) where
  left := L s
  right := aim s (fun n => (s n).right_prop)
  pair := aim s (fun n => (s n).pair_prop)
  iso := (r s).pairIso (m s) (fits s) (leftFits s)
    (beamFits s (fun n => (s n).right_prop))
    (beamFits s (fun n => (s n).pair_prop))
    (fun n => (s n).iso)
  left_exact := (r s).exact _ (fun n => (s n).left_exact)
  right_exact := aimExact s _
  pair_exact := aimExact s _
  left_rank X := left_ray.value (R s (L s X)) _ (fun n => (s n).rank X)
  right_rank := aimRank s _ right_ray
  pair_rank := aimRank s _ pair_ray
  right_scales := aimScales s _ right_ray
  pair_scales := aimScales s _ pair_ray
  read := read s
  read_right := aimRead s _ right_ray
  read_pair := aimRead s _ pair_ray
  read_adds h := (m s).avg_counts (fun n => (s n).valid.adds h)
  read_bound {f} _ h X := weightSeq.abs_le_mul (x := glyph s f X) ((t s).mass_ok X)
    (fun n => (s n).valid.bound h (X.1 n))
  read_act {f} _ h X Y := weightSeq.conv_eq (x := glyph s f ((back s).act X Y))
    ((r s).decent X) (glyph_ok s h Y) (fun n => (s n).valid.act h (X.1 n) (Y.1 n))

include s in
private lemma pairable [∀ n, TensorExact (C n)] [∀ n, QLinear (C n)] [∀ n, QLinear (M n)] :
    U.Pairable :=
  ⟨(r s).cat, (m s).cat, inferInstance, inferInstance, (r s).tensor, (r s).tensor_exact,
    inferInstance, inferInstance, hall s, ⟨duet s⟩⟩

end Film

public lemma Duo.Screenable.pairable (h : U.Screenable) : U.Pairable := by
  choose C M a b t e p q s using h
  exact Film.pairable (C := C) (M := M) (fun n => (s n).some)

end OAI.NumberTheory.Langlands.Fock
