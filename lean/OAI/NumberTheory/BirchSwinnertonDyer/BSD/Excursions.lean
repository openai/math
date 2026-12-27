module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Excursion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Assembly.Brackets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Assembly.Leg
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Post


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Odd.Assembly
open P2 P4 Log BSD.Bound
open Trip

namespace RawLaw

variable {A : Type*} [Ring A] (m : BSD.Shape) {S U V : Subring A} (l : U ≤ S) (r : V ≤ S)
    {X X' : RawOver U} {Y Y' : RawOver V}
    (x : X ⟶ X') (y : Y ⟶ Y')

lemma square
    (f : (RawOver.enlarge l).obj X ⟶ (RawOver.enlarge r).obj Y)
    (f' : (RawOver.enlarge l).obj X' ⟶ (RawOver.enlarge r).obj Y')
    (h : (RawOver.enlarge l).map x ≫ f' = f ≫ (RawOver.enlarge r).map y) :
    (Raw.copies m).map x.raw ≫ (Raw.copies m).map f'.raw =
      (Raw.copies m).map f.raw ≫ (Raw.copies m).map y.raw := by
  have e := congrArg (amp S m).map h
  simp only [Functor.map_comp] at e
  exact e

lemma sum {I J : Type} [Fintype I] [Fintype J]
    (f : I → J → ((RawOver.enlarge l).obj X ⟶ (RawOver.enlarge r).obj Y))
    (g : I → J → ((RawOver.enlarge r).obj Y' ⟶ (RawOver.enlarge l).obj X'))
    (w : ℕ)
    (h : ∑ i, ∑ j, f i j ≫ (RawOver.enlarge r).map y ≫ g i j =
      w • (RawOver.enlarge l).map x) :
    ∑ i, ∑ j, (Raw.copies m).map (f i j).raw ≫
      (Raw.copies m).map y.raw ≫ (Raw.copies m).map (g i j).raw =
      w • (Raw.copies m).map x.raw := by
  have e := congrArg (amp S m).map h
  simp only [Functor.map_sum, Functor.map_comp, Functor.map_nsmul] at e
  exact e

end RawLaw

structure Scene (R : Realization) [R.World] (P : Primary) (r : Config) (q : Route r.β) where
  e : Square.Extra
  ok : Square.Extra.Valid P R.b r q e
  post : Square.Envelope R P (Square.pack r q e)

namespace Scene

variable {R : Realization} [R.World] {P : Primary} {r : Config} {q : Route r.β}
variable (s : Scene R P r q)

abbrev plan := Square.pack r q s.e
abbrev axes := s.plan.toCouple

/-! ## Spectator retracts and masks -/

abbrev xcount : ℕ := ⌈s.e.h/R.b⌉₊

-- via plan, for dot notation
abbrev ycount : ℕ := ⌈R.b/s.plan.a⌉₊

abbrev xsplit :
    Factor (R.arch q.x q.p (q.p+s.e.h)) (s.axes.L₁ R) s.xcount :=
  factorArch R _ _ s.ok.h_pos

abbrev ysplit :
    Factor (s.axes.R₁ R) (R.arch q.y 0 q.a) s.ycount :=
  factorOne R _ q.pos

abbrev Y := Fin s.ycount × Colors q
abbrev X := Fin s.xcount

abbrev ini (i : s.Y) := s.ysplit.out i.1 ≫ ink R q i.2
abbrev fin (i : s.Y) := ink R q i.2 ≫ s.ysplit.inn i.1

lemma mask :
    ∑ i, s.ini i ≫ run R (chain R q) q.a ≫ s.fin i = q.weight • 𝟙 _ := by
  rw [Fintype.sum_prod_type, ← s.ysplit.total, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have :
      s.ysplit.out i ≫ (q.weight • 𝟙 _) ≫ s.ysplit.inn i =
      q.weight • (s.ysplit.out i ≫ s.ysplit.inn i) := by
    rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul]
  rw [← this, ← ink_chain R q]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, ini, fin, Category.assoc]

/-! ## Bracket entries -/

abbrev F₀ (i : s.Y) (j : s.X) :=
  outbound R s.axes s.post.f (s.ini i) (s.xsplit.out j)

abbrev F₁ (i : s.Y) (j : s.X) :=
  outbound R s.axes s.post.F (s.ini i) (s.xsplit.out j)

abbrev B₁ (i : s.Y) (j : s.X) :=
  inbound R s.axes s.post.g (s.xsplit.inn j) (s.fin i)

abbrev xOn := crop R q.x q.p s.e.t' q.p q.t
abbrev yOn := crop R q.y 0 s.e.u' 0 s.e.u
abbrev xEnd := crop R q.x q.p s.e.t' q.p q.z
abbrev yLong := run R (chain R q) s.e.u'

lemma short (i : s.Y) (j : s.X) :
    (leftF R s.axes).map s.xOn ≫ s.F₀ i j =
      s.F₁ i j ≫ (rightF R s.axes).map s.yOn :=
  outbound_square R s.axes s.post.short (s.ini i) (s.xsplit.out j)

lemma cancel :
    ∑ i, ∑ j, s.F₁ i j ≫ (rightF R s.axes).map s.yLong ≫ s.B₁ i j =
      q.weight • (leftF R s.axes).map s.xEnd := by
  have square :
      s.post.F ≫ (s.axes.K R).map (𝟙 _) s.yLong ≫ s.post.g =
        (s.axes.K R).map s.xEnd (run R (chain R q) q.a) :=
    s.post.cancel (chain R q)
  exact round_trip R s.axes square s.xsplit q.weight s.mask

abbrev f₀ (i : s.Y) (j : s.X) :
    R.archL q.x P.obj.ι q.p q.t ⟶ R.archL q.y P.obj.ι 0 s.e.u :=
   (Raw.copies P.obj.ι).map (s.F₀ i j).raw
abbrev f₁ (i : s.Y) (j : s.X) :
    R.archL q.x P.obj.ι q.p s.e.t' ⟶ R.archL q.y P.obj.ι 0 s.e.u' :=
   (Raw.copies P.obj.ι).map (s.F₁ i j).raw
abbrev b₁ (i : s.Y) (j : s.X) :
    R.archL q.y P.obj.ι 0 s.e.u' ⟶ R.archL q.x P.obj.ι q.p q.z :=
   (Raw.copies P.obj.ι).map (s.B₁ i j).raw

lemma short_amp (i : s.Y) (j : s.X) :
    R.cropL q.x P.obj.ι q.p s.e.t' q.p q.t ≫ s.f₀ i j =
      s.f₁ i j ≫ R.cropL q.y P.obj.ι 0 s.e.u' 0 s.e.u :=
  RawLaw.square P.obj.ι (s.axes.cross R).left (s.axes.cross R).right
    s.xOn s.yOn (s.F₁ i j) (s.F₀ i j) (s.short i j)

lemma cancel_amp :
    ∑ i, ∑ j, s.f₁ i j ≫ many R P q.y q.list 0 s.e.u' q.n ≫ s.b₁ i j =
      q.weight • R.cropL q.x P.obj.ι q.p s.e.t' q.p q.z := by
  rw [← chain_many]
  exact RawLaw.sum P.obj.ι (s.axes.cross R).left (s.axes.cross R).right
    s.xEnd s.yLong s.F₁ s.B₁ q.weight s.cancel

/-! ## Packet -/

abbrev count := Fintype.card (s.Y × s.X)

abbrev label : Fin s.count ≃ s.Y × s.X := (Fintype.equivFin _).symm

lemma count_le :
    (s.count : ℝ) ≤ 512^q.n * r.c * (q.a + q.a⁻¹) := by
  have c : s.count = (s.ycount * 512^q.n) * s.xcount := by
    simp only [count, Y, X, Colors, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  rw [c]
  push_cast
  calc
    _ = 512^q.n * (s.xcount * s.ycount : ℝ) := by ring
    _ ≤ _ := by
      rw [mul_assoc _ r.c]
      exact mul_le_mul_of_nonneg_left s.ok.bound (by positivity)

def packet : Packet R P r q where
  t' := s.e.t'
  bg := s.e.bg
  s := 0
  u := s.e.u
  u' := s.e.u'
  count := s.count
  A k := s.f₀ (s.label k).1 (s.label k).2
  long k := s.f₁ (s.label k).1 (s.label k).2
  B k := s.b₁ (s.label k).1 (s.label k).2
  x_long := s.ok.proper.long
  width_lo := by rw [sub_zero]; exact s.ok.width_lo
  width_hi := by rw [sub_zero]; exact s.ok.width_hi
  y_short := s.ok.y_short
  y_long := s.ok.proper.longer
  start := by rw [abs_zero]; exact (abs_nonneg _).trans s.ok.stop
  size := s.ok.size
  stop := s.ok.stop
  bound := s.count_le
  supp_A k := Raw.sumMap_over fun _ => (s.F₀ (s.label k).1 (s.label k).2).raw_over
  supp_B k := Raw.sumMap_over fun _ => (s.B₁ (s.label k).1 (s.label k).2).raw_over
  short k := s.short_amp _ _
  there k := s.post.there (s.ini (s.label k).1) (s.xsplit.out (s.label k).2)
  back k := s.post.back (s.xsplit.inn (s.label k).2) (s.fin (s.label k).1)
  cancel := by
    rw [s.label.sum_comp (fun ij =>
      s.f₁ ij.1 ij.2 ≫ many R P q.y q.list 0 s.e.u' q.n ≫ s.b₁ ij.1 ij.2),
      Fintype.sum_prod_type]
    exact s.cancel_amp

end Scene

/-! ## Expenses -/

variable {I J : Type} {R : Realization} [R.World] {P : Primary} {u : I → ℝ}

lemma cheap_arch (x : I → ℝ) {p z : I → ℝ} (hp : ExpLin u p) (hz : ExpLin u z) :
    R.plot.GoodOver (.quick u) (fun i => 𝟙 (R.arch (x i) (p i) (z i))) :=
  R.good_arch x (Budget.quick_sm.mpr ((hz.sub hp).max (ExpLin.const _ 0)))

omit [R.World] in
lemma copies_cheap (m : BSD.Shape) {b : Budget I} {S : I → Subring R.A}
    {X Y : ∀ i, RawOver (S i)} {f : ∀ i, X i ⟶ Y i}
    (h : R.plot.GoodOver b f) :
    Cheap R.plot b (fun i => (Raw.copies m).map (f i).raw) :=
  Plot.good_copies (b.room m) (fun i => (f i).raw) h

variable {r : Config} {q : I → Route r.β}

lemma cheap_pair (sq : Route.Speed u q) (s : ∀ i, Scene R P r (q i))
    (moves : Square.Moves u (fun i => (s i).plan))
    (hf : R.plot.GoodOver (.quick u) (fun i => (s i).post.f))
    (hg : R.plot.GoodOver (.quick u) (fun i => (s i).post.g))
    (ρ : J → I) (y : ∀ j, (s (ρ j)).Y) (x : ∀ j, (s (ρ j)).X) :
    Cheap R.plot (.quick (u ∘ ρ)) (fun j => (s (ρ j)).f₀ (y j) (x j)) ∧
    Cheap R.plot (.quick (u ∘ ρ)) (fun j => (s (ρ j)).b₁ (y j) (x j)) := by
  let xx j := (q (ρ j)).x
  let yy j := (q (ρ j)).y
  let axes j := (s (ρ j)).axes
  have hx := good_factorArch R xx (fun j => (q (ρ j)).p)
    (fun j => (s (ρ j)).ok.h_pos) (Budget.quick_sm.mpr (moves.h.comp ρ)) x
  have hy := good_factorOne R yy (fun j => (q (ρ j)).pos)
    (Budget.quick_sm.mpr (sq.cutoff.comp ρ)) (fun j => (y j).1)
  have hi := good_ink R sq ρ (fun j => (y j).2)
  constructor
  · exact copies_cheap _ (good_outbound R axes
      (cheap_arch xx (sq.start.comp ρ) (sq.short.comp ρ))
      (cheap_arch yy (ExpLin.const _ 0) (moves.u.comp ρ))
      (hf.pull ρ) (hy.1.comp hi) hx.1)
  · exact copies_cheap _ (good_inbound R axes
      (cheap_arch yy (ExpLin.const _ 0) (moves.u'.comp ρ))
      (cheap_arch xx (sq.start.comp ρ) (sq.long.comp ρ))
      (hg.pull ρ) hx.2 (hi.comp hy.2))

lemma moves_quick {qs : I → Square} (h : Square.Moves u qs) :
    Square.Moves (Budget.quick u).u qs := by
  cases h
  constructor <;> exact Controlled.mono (by assumption) (Budget.quick_speed u)

lemma excursions (R : Realization) [R.World] (P : Primary) : Excursion R P := by
  obtain ⟨r,tune⟩ := Square.tune P R.b R.b_pos
  refine ⟨r, ?_⟩
  intro I u q sq
  obtain ⟨e,ok,moves⟩ := tune sq
  obtain ⟨post,hf,_,hg⟩ := Square.post R P (moves_quick moves) (fun i => (ok i).proper)
  let s (i) : Scene R P r (q i) := ⟨e i, ok i, post i⟩
  refine ⟨fun i => (s i).packet, ?_⟩
  let J := Σ i, Fin (s i).count
  exact cheap_pair sq s moves hf hg (Sigma.fst : J → I)
    (fun ij => ((s ij.1).label ij.2).1)
    (fun ij => ((s ij.1).label ij.2).2)

end BSD.P3.Odd.Assembly

namespace BSD.P2.Realization

open P4 P3.Odd

public theorem excursion (R : Realization) [R.World] (P : Primary) : Excursion R P :=
  Assembly.excursions R P

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
