module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Voice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-! Splitting the p-division fibers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song

open Common Filter Function Topology
open scoped Nat LocalNorm

variable [Palette] {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : AlgebraicClosure ℚ →+* AlgebraicClosure K}

local notation "Ka" => AlgebraicClosure K
local notation "G" => GalAbs K
local notation "rest" => GalAbs.ratRest e
local notation "β" g:max => Units.val (beta p (rest g))
local notation "O" => Gauss ℤ_[p]
local notation "gal" g:max => AlgEquiv.restrictScalars ℚ (g : G)

local notation "Pts" => refE.pts Ka

namespace Rod
variable (B : Rod p e)

/-- Étale direction, including prime-to-p torsion. -/
def Mute (x : Pts) : Prop :=
  ∃ (r : ℕ), ¬ p.val ∣ r ∧ ∃ n v, r • x = note p e n ((1-B.idm)*v)

lemma rise (n k : ℕ) (v : O) :
    note p e n ((1-B.idm)*v) =
      note p e (k+n) ((1-B.idm)*((p.val ^ k) • v)) := by
  rw [← smul_note p e (show k+n=k+n from rfl), mul_smul_comm,
    map_nsmul]

def rear : AddSubgroup (Pts) where
  carrier := {x | B.Mute x}
  zero_mem' := ⟨1, p.prop.not_dvd_one, 0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨r,hr,n,v,hx⟩
    exact ⟨r,hr,n,-v, by rw [smul_neg, hx, mul_neg, map_neg]⟩
  add_mem' := by
    rintro x y ⟨r,hr,n,v,hx⟩ ⟨s,hs,m,w,hy⟩
    refine ⟨r*s, p.prop.not_dvd_mul hr hs, n+m,
      s • ((p.val ^ m) • v) + r • ((p.val ^ n) • w), ?_⟩
    rw [smul_add, mul_smul, smul_comm, hx, mul_smul, hy,
      B.rise n m, add_comm m, B.rise m n, mul_add,
      map_add, mul_smul_comm s, mul_smul_comm r, map_nsmul, map_nsmul]

lemma rear_gal {x} (hx : x ∈ B.rear) (g : G) : gal g • x ∈ B.rear := by
  obtain ⟨r,hr,n,v,hx⟩ := hx
  exact ⟨r,hr,n,β g * v,
    by rw [smul_comm, hx, gal_note p e (B.fixes g), mul_left_comm]⟩

lemma meet {x} (hx : x ∈ B.H) (hx' : x ∈ B.rear) : x = 0 := by
  obtain ⟨r,hr,n,v,hx'⟩ := hx'
  apply B.tors hx hr
  have hh := B.H.nsmul_mem hx r
  rw [hx', B.note_mem_iff, ← mul_assoc, mul_sub, mul_one, B.idm_sq, sub_self,
      zero_mul] at hh
  rw [hx', ← (note_inj p e n).mpr hh, map_zero]

lemma unique {s b s' b'} (hs : s ∈ B.H) (hb : b ∈ B.rear)
    (hs' : s' ∈ B.H) (hb' : b' ∈ B.rear) (he : s + b = s' + b') :
    s = s' ∧ b = b' := by
  have h : s - s' = b' - b := by rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
  have := B.meet (B.H.sub_mem hs hs') (h.symm ▸ B.rear.sub_mem hb' hb)
  exact ⟨sub_eq_zero.mp this, (sub_eq_zero.mp (h ▸ this)).symm⟩

lemma rear_tors {x} (hx : x ∈ B.rear) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨r,hr,n,v,hx⟩ := hx

  have rp : 0 < r := Nat.pos_of_ne_zero (fun h => hr (by rw [h]; simp))
  exact ⟨p.val ^ n * r, Nat.mul_pos (NeZero.pos _) rp, by
    rw [mul_smul, hx, ← note_range p e]
    exact ⟨_,rfl⟩⟩

lemma front_note (n : ℕ) (v : O) : note p e n (B.idm * v) ∈ B.H := by
  rw [B.note_mem_iff, ← mul_assoc, B.idm_sq]

lemma rear_note (n : ℕ) (v : O) : note p e n ((1-B.idm)*v) ∈ B.rear :=
  ⟨1, p.prop.not_dvd_one, n, v, one_smul ..⟩

lemma front_eq {s b} (hs : s ∈ B.H) (hb : b ∈ B.rear) {n : ℕ} {v : O}
    (he : s + b = note p e n v) :
    s = note p e n (B.idm*v) :=
  (B.unique hs hb (B.front_note n v) (B.rear_note n v) (by
    rw [he, ← map_add, sub_mul, one_mul, add_sub_cancel])).1

lemma separate {x : Pts} {d : ℕ} (hd : 0 < d) (hx : d • x = 0) :
    ∃ s ∈ B.H, ∃ b ∈ B.rear, s + b = x := by
  obtain ⟨n,r,hr,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' _ p.prop.ne_one
  rw [mul_smul, ← note_range p e] at hx
  obtain ⟨v,hv⟩ := hx
  obtain ⟨s,hs,hv'⟩ := B.div_mem (B.front_note n v) (Nat.pos_of_mul_pos_left hd)
  refine ⟨s,hs,x-s,⟨r, hr, n, v, ?_⟩, add_sub_cancel ..⟩
  rw [smul_sub, ← hv, hv', sub_mul, one_mul, map_sub]

lemma separate_upper {x s b : Pts} (hs : s ∈ B.H) (hb : b ∈ B.rear)
    {d : ℕ} (hd : 0 < d) (hx : d • x = s + b) :
    ∃ w ∈ B.H, ∃ v ∈ B.rear, w + v = x ∧ d • w = s ∧ d • v = b := by
  obtain ⟨s₀,h₀,e₀⟩ := B.div_mem hs hd
  obtain ⟨n,hn,hb'⟩ := B.rear_tors hb
  have : d • (x - s₀) = b := by rw [smul_sub, hx, e₀, add_sub_cancel_left]
  obtain ⟨u,hu,v,hv,e⟩ := B.separate (x := x - s₀) (Nat.mul_pos hn hd)
    (by rw [mul_smul, this, hb'])
  have eq : (s₀ + u) + v = x := by rw [add_assoc, e, add_sub_cancel]
  have hm := B.H.add_mem h₀ hu
  exact ⟨_,hm,v,hv,eq,B.unique (B.H.nsmul_mem hm d) (B.rear.nsmul_mem hv d)
    hs hb (by rw [← smul_add, eq, hx])⟩

lemma rear_div {x} (hx : x ∈ B.rear) (n : ℕ) :
    ∃ y ∈ B.rear, (p.val ^ n) • y = x := by
  obtain ⟨y,hy⟩ := refE.surjective_nsmul (algebraMap ℚ Ka) (p.val ^ n) x
  obtain ⟨_,_,b,hb,_,_,hb'⟩ := B.separate_upper B.H.zero_mem hx (NeZero.pos (p.val ^ n))
    (x := y) (by rw [zero_add]; exact hy)
  exact ⟨b,hb,hb'⟩

def rearHall : Hall p K where
  H := B.rear
  gal_mem := B.rear_gal
  div_mem := B.rear_div

def merge {s b} (hs : s ∈ B.H) (hb : b ∈ B.rear) {x}
    (he : s + b = x) (k : ℕ) :
    (B.hall.Row k s × B.rearHall.Row k b) ≃ {y : Pts // (p.val ^ k) • y = x} :=
  Equiv.ofBijective (fun a => ⟨a.1.val + a.2.val, by
    rw [smul_add, a.1.property.2, a.2.property.2, he]⟩) (by
      refine ⟨?_, ?_⟩
      · rintro ⟨u,v⟩ ⟨u',v'⟩ eq
        obtain ⟨e,e'⟩ := B.unique u.property.1 v.property.1 u'.property.1 v'.property.1
          (congrArg Subtype.val eq)
        exact Prod.ext (Subtype.ext e) (Subtype.ext e')
      · intro y
        obtain ⟨s',h₁,b',h₂,e,es,eb⟩ :=
          B.separate_upper hs hb (NeZero.pos _) (y.property.trans he.symm)
        exact ⟨(⟨s',h₁,es⟩,⟨b',h₂,eb⟩), Subtype.ext e⟩)

end Rod

namespace Hall
variable (M : Hall p K)

def combine (k n : ℕ) (x : Pts) :
    (Σ y : M.Row k x, M.Row n y.val) ≃ M.Row (k+n) x where
  toFun a := ⟨a.2.val, a.2.property.1, by rw [pow_add, mul_smul, a.2.property.2, a.1.property.2]⟩
  invFun r := ⟨⟨_, M.H.nsmul_mem r.property.1 _, by rw [← mul_smul, ← pow_add]; exact r.property.2⟩,
                ⟨r.val, r.property.1, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨y,hy⟩,⟨r,hr,(e : _ = y)⟩⟩
    subst y
    rfl
  right_inv _ := rfl

lemma prod_combine (k n : ℕ) (x : Pts) (f : Pts → Ka) :
    ∏ᶠ r : M.Row (k+n) x, f r.val =
      ∏ᶠ y : M.Row k x, ∏ᶠ r : M.Row n y.val, f r.val := by
  let := Fintype.ofFinite (M.Row k x)
  let := fun y => Fintype.ofFinite (M.Row n y)
  rw [← finprod_comp_equiv (M.combine k n x) (f := fun r => f r.val)]
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sigma]
  rfl

lemma prod_zero {x : Pts} (hx : x ∈ M.H) (f : Pts → Ka) :
    ∏ᶠ y : M.Row 0 x, f y.val = f x := by
  let : Unique (M.Row 0 x) := ⟨⟨⟨x,hx,by simp⟩⟩, fun y => Subtype.ext (by simpa using y.property.2)⟩
  rw [finprod_eq_prod_of_fintype, Fintype.prod_unique]
  rfl

end Hall
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
