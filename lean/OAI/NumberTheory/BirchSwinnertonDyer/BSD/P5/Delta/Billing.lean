module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Stamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Tempo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed.Whistle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Test.Socket.SocketDigit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismBandRank

/-!
# Arithmetic bit cost

On a short venue, the integral stripe cuts on the fixed p-band are
arithmetically tame with logarithmic parameter. Indeed sector pressure
for digits gives tame Laurent entries; at this finite place, strict,
so get the estimate directly on the band too.

Used to estimate arithmetic duty of the rebate bits.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory Log P3.Stars P3.Vol P4 BSD.Bound Depth

variable {P : BSD.Probe} [P.Saturated]

section Strict

open P4 Rays Wide
variable {I : Type} {u : I → ℝ}

private lemma strict_price {V : Type} {o : V} {h : V → ℝ}
    {C : Type*} [Category* C] [Preadditive C] [RankCat C]
    {T : TameSys C} [T.Law] [T.RankComplete]
    {N : Pack C} [T.Packs N] {A : Atlantic o h T N}
    {v m : I → ℝ} {f : I → (A ⟶ A)} {r : ℝ} (g : Gauge u v m r f)
    {p : V} (hp : p ≠ o) (strict : ∀ i, ((f i).finiteMap p hp).Fits 1) (a b : ℤ) :
    T.GoodMap u (fun i => ((f i).finiteMap p hp).app ((strict i).refl a) ((strict i).refl b)) := by
  let c := A.coords.band p
  have hc : Band.Coords.Test T u (fun _ => c) :=
    A.tame_coords.band (.const ..) (fun _ => ()) (.const ..)
  refine Band.app_of_laurent ?_ hc hc (.const ..) (.const ..) (.const ..) (.const ..) _ _
  have e := g.shift (p:=fun _ => p) (.const ..)
  simp only [Atlantic.Hom.match_local _ _ hp] at e
  exact ⟨e.source, e.target, e.entries, Band.proper_laurent _ _ (.one _) strict⟩

end Strict

section Sector

open Time

variable {C : Context}

private lemma digit_price {x : Ribbon} (hx : x.Valid C)
    {p : Nat.Primes} (hp : x.ShortAt p) (a b : ℤ)
    {σ : ℕ → Rays.Times} (s : ∀ n, IsSector x.star.face (σ n))
    (d : ∀ n : ℕ, x.Digit (Real.log 2 * (n+1 : ℝ)) (σ n)) :
    C.tame.GoodMap digitParam (fun n => (hx.bandPrism hp a b).cut (σ n)) := by
  have mn : Moderate digitParam (fun n => n) := Poly.refl _
  choose j hj g hk hσ using d
  obtain ⟨_,_,_,_,_,_,h⟩ := ((Ribbon.Speed.fixed hx).mono (.const digitParam 0)).stripe_urge
    s hj mn (.const _ (Real.log 2)) (fun n => by rw [add_comm]; exact hk n) hσ
  have e : (Place.finite p : Place ℚ) ≠ .infinite () := by simp
  exact strict_price h e (fun n => hx.prism_strict hp _) a b

end Sector

section Wall

open Time

/-- Orthogonal sums need not be estimated here: after removing the
finite set of endpoints, the two digit conventions agree. -/
private lemma stripe_equal {ι : Type} {I : Finset ι}
    {C : Type*} [Category* C] [Preadditive C]
    {X : C} (Q : SectorProj I X) (h : Q.Free)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    (d : ClockFace) (n) :
    Q.cut {t | t i - t j ∈ stripe .west d n} =
      Q.cut {t | t i - t j ∈ stripe .east d n} := by
  classical
  let S : Finset (Fin (n+1) → Bool) := Finset.univ
  let W := S.image d.lower ∪ S.image d.upper
  let V := ⋃ r ∈ W, slab i j r 0
  have sec : IsSector I V := .biUnion fun _ _ => .slab hi hj ..
  have v : 𝟙 _ ≫ Q.cut V = 0 := by
    refine Q.comp_cut_biUnion_eq_zero _ (fun _ _ => .slab hi hj ..) (fun r _ => ?_)
    rw [Category.id_comp]
    apply h hi hj ne r
    intro ε pos
    rw [← Q.inter (.slab hi hj ..) (.slab hi hj ..), Set.inter_eq_self_of_subset_left]
    rintro t ⟨a,b⟩
    constructor <;> linarith
  rw [Category.id_comp] at v
  have out : Q.cut Vᶜ = 𝟙 _ := by rw [Q.compl sec,Q.univ,v,sub_zero]
  rw [← Category.id_comp (Q.cut _), ← Category.id_comp (Q.cut {t | _ ∈ stripe .east d n}),
    ← out,← Q.inter sec.compl (stripe_sector hi hj ..),
    ← Q.inter sec.compl (stripe_sector hi hj ..)]
  congr 1
  ext t
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,stripe_cells,Set.mem_iUnion]
  refine and_congr_right fun tV => exists_congr fun s => ?_
  have a {r} (rW : r ∈ W) : t i - t j ≠ r :=
    fun eq => tV (Set.mem_iUnion₂.mpr ⟨r,rW,by constructor <;> simp [eq]⟩)
  have w {x y : ℝ} (h : x ≠ y) : x ≤ y ↔ x < y := ⟨fun e => e.lt_of_ne h,le_of_lt⟩
  exact and_congr
    (w (a (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _)))).symm)
    (w (a (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _))))).symm

end Wall

namespace Venue

open Time

variable {s : Setting} {S : Venue s.k}

/-- Spoke digit sector. -/
def asks (S : Venue s.k) (i : ℝ) (c : Edge) (d : ClockFace) (n : ℕ) :
    Set (ℝ → ℝ) :=
  {t | t i - t S.root ∈ stripe c d n}

/-- Spoke price at fixed star, allowing either endpoint convention. -/
theorem asks_price (p : Stamp) (h : S.Calm) {i} (hi : S.Leaf i)
    (c : Edge) (d : ClockFace)
    (fit : ∀ t, 0 < S.wind i () t → t ∈ d.frame) :
    s.W.tameA.GoodMap digitParam (fun n => (S.sharp p h).cut (S.asks i c d n)) := by
  let a : s.C.Coast := ⟨S.toAster, (s.C.stars_valid _).mpr S.live⟩
  let b : a.Socket :=
    ⟨i,hi.1,d,
      fun _ ht => fit _ (ht _ hi),
      fun e => (hi.2 e).elim⟩
  refine (digit_price (S.book_valid p) h 0 S.rim (σ := fun n => b.stripe n)
    (fun n => stripe_sector hi.1 S.root_mem .west d n)
    (b.digit rfl hi (s.C.rock_times a).subset)).congr (fun n => ?_)
  cases c
  · rfl
  · exact stripe_equal _ ((S.book_valid p).bandPrism_free h (0:ℤ) S.rim)
      hi.1 S.root_mem hi.2 d n

end Venue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
