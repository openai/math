module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Seq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Reckon
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Mates

/-!
# Exact sequence law
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common Common.Hodge Module
open scoped TensorProduct BSD.ModuleTop
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}
  {V : CRep ℚ_[p] (Gp p)}


open _root_.CategoryTheory CategoryTheory

namespace Interlude

variable {ι κ R M N P : Type} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  {A B C : Trio R} {f : Trio.Hom A B} {g : Trio.Hom B C}
  (s : M ≃ₗ[R] A.H1) (t : N ≃ₗ[R] B.H1) (u : P ≃ₗ[R] C.H1)
  {i : M →ₗ[R] N} {j : N →ₗ[R] P}
  (hi : ∀ x, f.h1 (s x) = t (i x)) (hj : ∀ x, g.h1 (t x) = u (j x))
  (a : Basis ι R M) (c : Basis κ R P)
include hi hj

private lemma move {a : Basis ι R M} {c : Basis κ R P} {d : Basis (ι ⊕ κ) R N}
    (h : Interlude i j a c d) :
    Interlude f.h1 g.h1 (a.map s) (c.map u) (d.map t) where
  left x := by rw [Basis.map_apply, hi, h.left, Basis.map_apply]
  zero x := by rw [Basis.map_apply,hj,h.zero,map_zero]
  right x := by rw [Basis.map_apply,hj,h.right,Basis.map_apply]

private lemma get (ha : A.Pure) (hc : C.Pure) (h : Trio.Ses f g) :
    ∃ d, Interlude i j a c d := by
  refine Interlude.exists i j a c ?_ ?_ ?_
  · intro x y e
    apply s.injective
    apply h.mono hc.zero
    rw [hi,hi,e]
  · intro x
    constructor
    · intro e
      obtain ⟨y,hy⟩ := (h.exact_h1 (t x)).mp (by rw [hj,e,map_zero])
      obtain ⟨y,rfl⟩ := s.surjective y
      exact ⟨y,t.injective ((hi _).symm.trans hy)⟩
    · rintro ⟨y,rfl⟩
      apply u.injective
      rw [← hj, ← hi, h.exact_h1.apply_apply_eq_zero, map_zero]
  · intro x
    obtain ⟨y,hy⟩ := h.epi ha.two (u x)
    obtain ⟨y,rfl⟩ := t.surjective y
    exact ⟨y,u.injective ((hj _).symm.trans hy)⟩

end Interlude

variable {A B C : CRep ℚ_[p] (Gp p)} (f : A ⟶ B) (g : B ⟶ C)
  {r : Coord A} {s : Coord B} {t : Coord C}
  (D)

namespace Coord.Shines

private def repTray (D : ColumnDisc K b) (a : K) (r : Coord A) (s : Coord B) (f : A ⟶ B) :
    (r.tray D a).Hom (s.tray D a) :=
  Tray.mkHom _ _ (r.rep s f _ _) (r.rep s f _ _) (r.rep s f _ _)
    (r.cubeMap_rep s f D.bot.toAlgHom D.bot.cont (D.bot_const a) D.bot_w)
    (r.cubeMap_rep s f D.top.toAlgHom D.top.cont (D.top_const a) D.top_w)

variable
  [Module.Finite ℚ_[p] A] [IsModuleTopology ℚ_[p] A]
  [Module.Finite ℚ_[p] B] [IsModuleTopology ℚ_[p] B]
  [Module.Finite ℚ_[p] C] [IsModuleTopology ℚ_[p] C]

private def riseMap (K : Base p) (f : A ⟶ B) : Font A K →ₗ[K] Font B K :=
  (DR.map (base p) f).baseChange K

variable (R : r.Shines b) (S : s.Shines b) (T : t.Shines b)
  {a : K} (ha : ClearAt A a) (hb : ClearAt B a) (hc : ClearAt C a)

private lemma rose (x) :
    (r.rep s f a 0).h1 (R.down ha x) = S.down hb (riseMap K f x) := by
  change (r.rep s f a 0).h1 (r.exp a x) = s.exp a ((DR.map (base p) f).baseChange K x)
  induction x using _root_.TensorProduct.inductionOn with
  | add x y i j => rw [map_add,map_add,i,j,map_add,map_add]
  | tmul => rw [LinearMap.baseChange_tmul,rep_exp]

omit [Module.Finite ℚ_[p] A] [IsModuleTopology ℚ_[p] A]   [Module.Finite ℚ_[p] B] [IsModuleTopology ℚ_[p] B] in
private lemma raised (a : K) (x) :
    (r.rep s f a b).h1 (R.up a x) = S.up a (r.repVert s f b x) := by
  apply (S.proj_bij a).1
  rw [proj_rep]
  exact (congrArg (r.repVert s f b) ((R.up a).symm_apply_apply x)).trans
    ((S.up a).symm_apply_apply _).symm

variable (hi : Injective f.hom) (he : Function.Exact f.hom g.hom) (hs : Surjective g.hom)
include hi he hs

private lemma beam_seq {ι κ : Type} [Fintype ι] [Fintype κ]
    {x : Basis ι K (Font A K)} {y : Basis κ K (Font C K)}
    {z : Basis (ι ⊕ κ) K (Font B K)}
    {x' : Basis ι K (r.Vert b)} {y' : Basis κ K (t.Vert b)}
    {z' : Basis (ι ⊕ κ) K (s.Vert b)}
    (lo : Interlude (riseMap K f) (riseMap K g) x y z)
    (hi' : Interlude (r.repVert s f b) (s.repVert t g b) x' y' z') :
    S.beam D hb z z' = R.beam D ha x x' + T.beam D hc y y' := by
  have low := lo.move _ _ _ (rose f R S ha hb) (rose g S T hb hc)
  have high := hi'.move _ _ _ (raised f R S a) (raised g S T a)
  exact Tray.gap_seq (a := R.low ha x) (a' := R.high a x')
    (c := T.low hc y) (c' := T.high a y')
    (z := S.low hb z) (z' := S.high a z')
    (R.ready D ha) (S.ready D hb) (T.ready D hc)
    (repTray D a r s f) (repTray D a s t g)
    (r.rep_ses s t f g hi he hs (algebraMap K D.R a) D.w) low high

include R S T ha hb hc

/-- Compare at `a` and `u` in common frames. -/
lemma test_seq {u : K} (hu : ClearAt A u) (hv : ClearAt B u) (hw : ClearAt C u) :
    finrank ℚ_[p] B = finrank ℚ_[p] A + finrank ℚ_[p] C ∧
    (gradient B D - gradient A D - gradient C D) * (pitch p a - pitch p u) =
      (deltaAt B u - deltaAt A u - deltaAt C u) -
      (deltaAt B a - deltaAt A a - deltaAt C a) := by
  obtain ⟨⟨x⟩,⟨x'⟩⟩ := R.frames
  obtain ⟨⟨y⟩,⟨y'⟩⟩ := T.frames
  obtain ⟨z,hz⟩ := Interlude.get _ _ _ (rose f R S ha hb) (rose g S T hb hc) x y
    (r.low_pure R.integral ha) (t.low_pure T.integral hc) (r.rep_ses s t f g hi he hs a 0)
  obtain ⟨z',hz'⟩ := Interlude.get _ _ _ (raised f R S a) (raised g S T a) x' y'
    (R.high_pure a) (T.high_pure a) (r.rep_ses s t f g hi he hs a b)
  constructor
  · rw [← S.vert_rank, finrank_eq_card_basis z', Fintype.card_sum,
      finrank_eq_card_basis r.b, finrank_eq_card_basis t.b]
  · linear_combination
      beam_seq D f g R S T ha hb hc hi he hs hz hz' -
      beam_seq D f g R S T hu hv hw hi he hs hz hz' -
      S.beam_diff D z z' hb hv + R.beam_diff D x x' ha hu + T.beam_diff D y y' hc hw

end Coord.Shines

variable
  [Module.Finite ℚ_[p] A] [IsModuleTopology ℚ_[p] A]
  [Module.Finite ℚ_[p] B] [IsModuleTopology ℚ_[p] B]
  [Module.Finite ℚ_[p] C] [IsModuleTopology ℚ_[p] C]

open Filter

lemma speed_seq (l : Lamp p)
    (R : r.Shines l.b) (S : s.Shines l.b) (T : t.Shines l.b)
    (hi : Injective f.hom) (he : Function.Exact f.hom g.hom) (hs : Surjective g.hom)
    (k c : ℤ)
    (h : ∀ a : ℚ_[p], a ≠ 0 → Regular A a → Regular B a → Regular C a →
      delta B a - delta A a - delta C a = k * Padic.valuation a + c) :
    speed B l - speed A l - speed C l = -(k : ℝ) := by
  obtain ⟨u,v,⟨hu,hu',hu''⟩,⟨hv,hv',hv''⟩,e⟩ := two_tests p (L := ℚ_[p])
    ((eventually_clear A).and ((eventually_clear B).and (eventually_clear C)))
  obtain ⟨rank,test⟩ := Coord.Shines.test_seq l.D f g R S T
    hu.at hu'.at hu''.at hi he hs hv.at hv'.at hv''.at
  rw [pitch_algebraMap,pitch_algebraMap,e,mul_one] at test
  have hs (a : ℚ_[p]) (ha : ClearAt A a) (hb : ClearAt B a) (hc : ClearAt C a) :
      let z := algebraMap ℚ_[p] l.K a
      deltaAt B z - deltaAt A z - deltaAt C z = k * pitch p a + c := by
    dsimp only
    rw [deltaAt_map,deltaAt_map,deltaAt_map,pitch_padic]
    exact_mod_cast h a ha.ne ha.regular hb.regular hc.regular
  rw [hs u hu hu' hu'', hs v hv hv' hv''] at test
  rw [speed,speed,speed,rank,Nat.cast_add]
  linear_combination test - k * e

theorem velocity_seq
    (hi : Injective f) (he : Function.Exact f g) (hs : Surjective g)
    (ha : Positive A) (hb : Positive B) (hc : Positive C)
    (k c : ℤ)
    (h : ∀ a : ℚ_[p], a ≠ 0 → Regular A a → Regular B a → Regular C a →
      delta B a - delta A a - delta C a = k * Padic.valuation a + c) :
    velocity B - velocity A - velocity C = -(k : ℝ) := by
  obtain ⟨r,hr⟩ := Coord.exists_integral (V := A)
  obtain ⟨s,hs'⟩ := Coord.exists_integral (V := B)
  obtain ⟨t,ht⟩ := Coord.exists_integral (V := C)
  rw [velocity,velocity,velocity, ← map_sub, ← map_sub]
  apply Lamp.limit_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [r.eventually_shines hr ha, s.eventually_shines hs' hb, t.eventually_shines ht hc]
    with l R S T
  exact (speed_seq f g l R S T hi he hs k c h).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
