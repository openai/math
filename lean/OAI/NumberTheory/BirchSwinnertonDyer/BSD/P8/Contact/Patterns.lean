module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Two
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

variable {V : WeierstrassCurve ℤ} {S T K : Type}
variable [CommRing S] [CommRing T] [Field K]
variable {E : EC ℚ} {P : Biext E.toGS E.toGS}
variable {n : ℕ}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag

/-- Shared parameters for both constructions. -/
structure Pattern where
  D : ℕ
  b : ℕ
  pos : 0 < D
  odd : Odd b
  cop : b.Coprime D
  big : 2*D^3 < b^2

namespace Pattern

variable (r : Pattern)

lemma bpos : 0 < r.b := by obtain ⟨k,h⟩ := r.odd; omega

lemma cop2 : r.b.Coprime (2*r.D) := (Nat.coprime_two_right.mpr r.odd).mul_right r.cop

lemma or_ne : (r.b : K) ≠ 0 ∨ (2 : K) * r.D ≠ 0 := by
  simpa using r.cop2.isCoprime.map (Int.castRingHom K)

def first : WeierstrassCurve ℤ := ⟨0,0,0,r.b,(r.D : ℤ)^2⟩

lemma Δ_first : r.first.Δ = -16 * (4*(r.b:ℤ)^3 + 27*(r.D:ℤ)^4) := by
  simp [first,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

lemma Δ_first_ne : r.first.Δ ≠ 0 := by
  have := r.pos
  rw [Δ_first]
  exact mul_ne_zero (by norm_num) (by positivity)

instance first_elliptic [CharZero K] (k : ℤ →+* K) : (r.first.map k).IsElliptic := by
  constructor
  rw [WeierstrassCurve.map_Δ,isUnit_iff_ne_zero,Subsingleton.elim k (Int.castRingHom K)]
  exact Int.cast_ne_zero.mpr r.Δ_first_ne

open WeierstrassCurve.Affine

lemma first_eq (a : ℤ →+* S) : (r.first.map a).toAffine.Equation 0 r.D := by
  simp [equation_iff,first]

lemma first_ns (k : ℤ →+* K) : (r.first.map k).toAffine.Nonsingular 0 r.D := by
  rw [nonsingular_iff]
  refine ⟨r.first_eq k,?_⟩
  simpa [first,eq_neg_iff_add_eq_zero, ← two_mul] using ((r.or_ne (K := K)).imp_left Ne.symm)

lemma exists_first : ∃ x : (sm r.first).pts ℤ, XY x 0 r.D :=
  exists_xy (r.first_eq _) (fun i => by rw [map_zero,map_natCast]; exact r.first_ns _)

def one : Mark r.first := ⟨_,r.exists_first.choose_spec.aff⟩
lemma one_xy : XY r.one.point 0 r.D := r.exists_first.choose_spec

lemma one_over (a : ℤ →+* S) : XY (r.one.over a) 0 r.D := by
  have h := r.one_xy.map a (show _ = a from rfl)
  rw [map_zero,map_natCast] at h
  exact h

lemma one_fixed (a : ℤ →+* S) (e : (r.D : S) = 0) :
    -r.one.over a = r.one.over a := by
  have m : XY (-r.one.point) 0 (- (r.D : ℤ)) := by
    simpa [negY,first] using r.one_xy.neg
  have h := m.map a (show _ = a from rfl)
  rw [map_zero,map_neg,map_neg,map_natCast,e,neg_zero] at h
  have j := r.one_over a
  rw [e] at j
  exact h.unique j

lemma first_root [IsDomain S] [CharZero S] {a : ℤ →+* S} {x : (sm r.first).pt a}
    (e : -x = x) (h : Aff x) : Root x (xc x) where
  one := map_zero _
  three := map_zero _
  xy := by
    have n := h.xy.neg
    rw [e] at n
    have m := (h.xy.inj n).2
    have : 2 * yc x = 0 := by simpa [first,negY,eq_neg_iff_add_eq_zero,← two_mul] using m
    rw [← (mul_eq_zero.mp this).resolve_left (by norm_num)]
    exact h.xy

variable (Q : Scroll r.first)

lemma first_exact_stamp [IsDomain S] [CharZero S] [CharZero K] {a : ℤ →+* S}
    (i : S →+* K) (hi : Function.Injective i)
    {x : (sm r.first).pt a} (e : -x = x) (h : Aff x) (m : ℕ) :
    (Q.stampAt (2*m+1) x x x here : S) = slopeNum (r.first.map a) (xc x) ^ m := by
  apply hi
  rw [Q.map_stampAt (odd_fixed e m) (.diag h) (.diag h) i rfl,map_pow,map_slopeNum]
  let k := i.comp a
  let z : (sm (r.first.map k)).pts K := (sm r.first).map i rfl x
  have g := (r.first_root e h).map i rfl
  have g' : Root z (i (xc x)) := ⟨g.one,g.three,g.xy⟩
  exact g'.stampAt (Q.base k) m

variable {p : Nat.Primes} {c : ℕ}

lemma one_lift (m : ℕ) (n : ℕ) [NeZero n] (hn : n = 2*m+1)
    (hc : Thick p n c) (h : p.val ^ depth p n c ∣ r.D) :
    ∃ x, n • x = r.one.pt (O p) ∧
      (sm r.first).map (cut p c) rfl x = r.one.over (ink p c) :=
  r.one.fixed_div p hc (by subst n; exact odd_fixed (r.one_fixed _ (vanishes p h)) m)

/-- The self stamp over the truncated ring, computed by lifting
to a 2-torsion point (so we can apply the field calculation there). -/
lemma level_stamp (m : ℕ) (hc : 0 < c) (hp : ¬ p.val ∣ 2) (h : p.val ^ c ∣ r.D) :
    let y := r.one.over (ink p c)
    (Q.stampAt (2*m+1) y y y here : Level p c) = r.b ^ m := by
  dsimp only
  have := level_local p hc
  have := cut_local p hc
  obtain ⟨x,nx,e⟩ := r.one.two_div p hc hp
    (by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp (r.one_fixed _ (vanishes p h)))
  have en : -x = x := neg_eq_iff_add_eq_zero.mpr (by rwa [two_smul] at nx)
  have aff : Aff x := aff_of_residue (cut p c) rfl (by rw [e]; exact r.one.aff _)
  have x0 : cut p c (xc x) = 0 := by
    rw [aff.map_x (cut p c) rfl,e,(r.one_over _).x_eq]
  rw [← e, ← Q.map_stampAt (odd_fixed en m) (.diag aff) (.diag aff) (cut p c) rfl,
      r.first_exact_stamp Q (inc p) Subtype.val_injective en aff m,
      map_pow,map_slopeNum,x0]
  simp [slopeNum,first]

/-- Instead lift to an n-division point. The stamp reduces
to exactly the one computed above. -/
theorem diagonal_first (B : Book r.first E P)
    (m : ℕ) [NeZero n] (hn : n = 2*m+1)
    (hc : Thick p n c) (hp : ¬ p.val ∣ 2) (h : p.val ^ depth p n c ∣ r.D) :
    ∃ s : (O p)ˣ, B.Diagonal n r.one r.one (incU p s) ∧
      cut p c s = (r.b : Level p c) ^ m := by
  have := level_local p hc.pos
  have := cut_local p hc.pos
  obtain ⟨x,nx,e⟩ := r.one_lift m n hn hc h
  have aff : Aff x := aff_of_residue (cut p c) rfl (by rw [e]; exact r.one.aff _)
  have g : On x (r.one.pt (O p)) (tab here) :=
    .of_aff aff (r.one.aff _) (near_of_residue (cut p c) rfl
      (by rw [map_sub,Mark.map,e,sub_self]; exact near_zero))
  refine ⟨_,B.diagonal_self (inc p) nx g,?_⟩
  rw [B.Q.map_stampAt nx g (.diag (r.one.aff _)) (cut p c) rfl,Mark.map,e]
  subst n
  exact r.level_stamp B.Q m hc.pos hp ((pow_dvd_pow _ (Nat.le_add_right ..)).trans h)

end Pattern

/-!
# Even construction

The cubic has three marked points, collinear and summing to zero.
At a prime dividing D they have coincided to depth vₚ(D) and so
are 3-torsion there. This gives the divisions needed for the diagonal
calculation. The local parameter t at the collision is computed
by the chord formula.
-/

namespace Pattern

variable (r : Pattern)

def second : WeierstrassCurve ℤ := ⟨0,-3*r.D,r.b,2*(r.D : ℤ)^2,0⟩

lemma Δ_second : r.second.Δ = 64*(r.D:ℤ)^6 - 27*(r.b:ℤ)^4 := by
  simp [second, WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

lemma Δ_second_ne : r.second.Δ ≠ 0 := by
  have : 2*(r.D:ℤ)^3 < (r.b:ℤ)^2 := by exact_mod_cast r.big
  rw [Δ_second]
  apply ne_of_lt
  linarith [sq_nonneg ((r.D:ℤ)^3), pow_lt_pow_left₀ this (by positivity) (by decide : 2 ≠ 0)]

instance second_elliptic [CharZero K] (k : ℤ →+* K) : (r.second.map k).IsElliptic := by
  constructor
  rw [WeierstrassCurve.map_Δ,isUnit_iff_ne_zero,Subsingleton.elim k (Int.castRingHom K)]
  exact Int.cast_ne_zero.mpr r.Δ_second_ne

open WeierstrassCurve.Affine

lemma second_eq (a : ℤ →+* S) (x y : S) :
    (r.second.map a).toAffine.Equation x y ↔ y^2 + r.b*y = x*(x-r.D)*(x-2*r.D) := by
  simp [equation_iff,second]
  ring_nf

lemma second_ns (k : ℤ →+* K) {x : K} (h : x = 0 ∨ x = r.D ∨ x = 2*r.D) :
    (r.second.map k).toAffine.Nonsingular x 0 := by
  rw [nonsingular_iff,second_eq]
  refine ⟨by rcases h with rfl|rfl|rfl <;> simp,?_⟩
  rcases r.or_ne (K := K) with b | d
  · right
    simpa [second] using b
  · left
    obtain ⟨t,u⟩ := mul_ne_zero_iff.mp d
    have : 2*(r.D:K)^2 ≠ 0 := mul_ne_zero t (pow_ne_zero _ u)
    simp [second]
    intro e
    apply this
    rcases h with rfl|rfl|rfl
    · linear_combination -e
    · linear_combination 2*e
    · linear_combination -e

lemma exists_second {x : ℤ} (h : x = 0 ∨ x = r.D ∨ x = 2*r.D) :
    ∃ y : Mark r.second, XY y.point x 0 := by
  obtain ⟨y,hy⟩ := exists_xy (a := algebraMap ℤ ℤ)
    ((r.second_eq _ x 0).mpr (by rcases h with rfl|rfl|rfl <;> simp))
    (fun i => by rw [map_zero]; apply second_ns; rcases h with rfl|rfl|rfl <;> simp)
  exact ⟨⟨y,hy.aff⟩,hy⟩

def start := (r.exists_second (.inl rfl)).choose
lemma start_xy (a : ℤ →+* S) : XY (r.start.over a) 0 0 := by
  have h := (r.exists_second (.inl rfl)).choose_spec.map a (show _ = a from rfl)
  simp only [map_zero] at h
  exact h

def middle := (r.exists_second (.inr (.inl rfl))).choose
lemma middle_xy (a : ℤ →+* S) : XY (r.middle.over a) r.D 0 := by
  have h := (r.exists_second (.inr (.inl rfl))).choose_spec.map a (show _ = a from rfl)
  simp only [map_zero,map_natCast] at h
  exact h

def finish := (r.exists_second (.inr (.inr rfl))).choose
lemma finish_xy (a : ℤ →+* S) : XY (r.finish.over a) (2*r.D) 0 := by
  have h := (r.exists_second (.inr (.inr rfl))).choose_spec.map a (show _ = a from rfl)
  simp only [map_zero,map_natCast,map_mul,map_ofNat] at h
  exact h

lemma collinear (a : ℤ →+* S) :
    r.start.over a + r.middle.over a + r.finish.over a = 0 := by
  let b := algebraMap ℤ ℤ
  have h : r.start.over b + r.middle.over b + r.finish.over b = 0 := by
    let k := algebraMap ℤ ℚ
    apply (sm r.second).map_injective_sep (IsFractionRing.injective ℤ ℚ) (show _ = k from rfl)
    rw [map_zero,map_add,map_add,Mark.map,Mark.map,Mark.map,← eq_neg_iff_add_eq_zero]
    have d : (r.D : ℚ) ≠ 0 := by exact_mod_cast r.pos.ne'
    have e := (r.start_xy k).chord (s := 0) (r.middle_xy k) d.symm (by simp)
    have n := (r.finish_xy k).neg
    simp [addY,negAddY,addX,negY,second] at e n
    symm
    apply n.unique
    rw [show (2*(r.D : ℚ)) = 3*r.D - r.D by ring]
    exact e
  have := congrArg ((sm r.second).map a (show _ = a from rfl)) h
  simpa using this

lemma met (a : ℤ →+* S) (e : (r.D : S) = 0) : r.middle.over a = r.start.over a :=
  (r.middle_xy a).unique (by rw [e]; exact r.start_xy _)

lemma apart (a : ℤ →+* S) (e : (r.D : S) ≠ 0) : r.middle.over a ≠ r.start.over a :=
  fun h => e ((r.middle_xy a).inj (h.symm ▸ r.start_xy a)).1

lemma apart_rat : r.middle.pt ℚ ≠ r.start.pt ℚ :=
  r.apart _ (by exact_mod_cast r.pos.ne')

lemma divide_pair {p : Nat.Primes} {c} [NeZero n] (hc : Thick p n c)
    (h : p.val ^ depth p n c ∣ r.D) (hn : n.Coprime 3) :
    (∃ x, n • x = r.start.pt (O p)) ∧ (∃ x, n • x = r.middle.pt (O p)) := by
  let a := ink p (depth p n c)
  have e := vanishes p h
  have s : r.finish.over a = r.start.over a :=
    (r.finish_xy a).unique (by rw [e,mul_zero]; exact r.start_xy _)
  have j : 3 • r.start.over a = 0 := by
    have := r.collinear a
    rwa [s,r.met a e,add_assoc,← three_nsmul] at this
  exact ⟨r.start.three_div p hc hn j,
    r.middle.three_div p hc hn (by rw [r.met a e]; exact j)⟩

lemma disjoint {p : Nat.Primes} (h : ¬ p.val ∣ r.D) :
    r.start.OnChart r.middle (algebraMap ℤ (O p)) := by
  apply Mark.chart_of_disjoint _ _ r.apart_rat
  apply aff_of_residue (modP p) rfl
  rw [map_sub,Mark.map,Mark.map,aff_iff]
  exact sub_ne_zero.mpr (r.apart _ (mt (ZMod.natCast_eq_zero_iff ..).mp h))

lemma near_field {k : ℤ →+* K} {v : (sm r.second).pt k} {x y s : K} (h : XY v x y)
    (hs : s * x = y+r.b) (xs : x ≠ 0) (sn : s ≠ 0) (ne : s^2 + 3*r.D - x ≠ 0) :
    Near (v - r.start.over k) ∧ t (v - r.start.over k) = s⁻¹ := by
  have g := (r.start_xy k).neg_field
  simp [second, negY] at g
  have m := g.chord h (s := s) xs.symm (by linear_combination -hs)
  let X := s^2 + 3*r.D - x
  have e : XY (v - r.start.over k) X (-s * X) := by
    rw [sub_eq_add_neg,add_comm]
    simp [negY,addX,negAddY,addY] at m
    rw [neg_mul]
    exact m
  obtain ⟨n,j⟩ := e.overlap ne (mul_ne_zero (neg_ne_zero.mpr sn) ne)
  refine ⟨n,j.trans ?_⟩
  have : X ≠ 0 := ne
  field_simp

lemma touch [Algebra ℚ K] (k : ℤ →+* K) :
    Near (r.middle.over k - r.start.over k) ∧
      t (r.middle.over k - r.start.over k) = r.D / r.b := by
  let a := algebraMap ℤ ℚ
  let i := algebraMap ℚ K
  let s : ℚ := r.b / r.D
  have d : 0 < (r.D : ℚ) := by exact_mod_cast r.pos
  have hs : 0 < s := by have := r.bpos; unfold s; positivity
  obtain ⟨n,e⟩ := r.near_field (s := s) (r.middle_xy a)
    (by rw [zero_add]; exact div_mul_cancel₀ _ d.ne') d.ne' hs.ne' (by nlinarith)
  have e' := n.map_t i (Subsingleton.elim _ k)
  rw [e,inv_div, map_div₀,map_natCast,map_natCast,map_sub,Mark.map,Mark.map] at e'
  exact ⟨by simpa using n.map i (Subsingleton.elim _ k),e'.symm⟩

end Pattern
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
