module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Willow.Goblet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pair

/-!
# Assembling the marking input to the ordered cup calculation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

namespace Willow

open Esis Polar Edge

variable {Φ : Sea p ≃+* ℂ} {s : Stair p} {a j : ℕ} {J : Subgroup (Zephyr p)}

open Balcony UpperHalfPlane

variable {t : Tail s}

def fore (k : Kite t) (f : Flute s a) : Bough s a :=
  ⟨f,t.l,k.P,k.P_ne_zero,k.P_down⟩

def aft (t : Tail s) (f : Flute s a) : Bough s a :=
  ⟨f,t.r,s.Q,s.Q_ne_zero,s.Q_down⟩

section Trace

abbrev Division (p : Nat.Primes) (x : Tor) := {y // p.val • y = x}
abbrev Lift {m} (M : Label (s.D m)) :=
  {N : Label (s.D (m+1)) // redLabel (s.step (Nat.le_succ _)) N = M}

variable (k : Kite t) (f : Flute s a) (G : Goblet Φ s)

def two {m} (M : Label (s.D m)) (N : Lift M) :
    Division p (spot M (k.P m)) × Division p (spot M (s.Q m)) :=
  ⟨⟨spot N.val (k.P _), by rw [nsmul_spot (s.succ _), k.P_down (Nat.le_succ m),N.property]⟩,
    ⟨spot N.val (s.Q _), by rw [nsmul_spot (s.succ _), s.Q_down (Nat.le_succ m),N.property]⟩⟩


lemma two_bij {m} (M : Label (s.D m)) : Function.Bijective (two k M) := by
  constructor
  · intro x y e
    exact Subtype.ext (k.spot_unique (Nat.le_succ _) (x.property.trans y.property.symm)
      (congrArg (·.1.val) e) (congrArg (·.2.val) e))
  · rintro ⟨x,y⟩
    obtain ⟨N,r,u,v⟩ := k.spot_both (Nat.le_succ m) M x.val y.val
      (by simpa using x.property) (by simpa using y.property)
    exact ⟨⟨N,r⟩,Prod.ext (Subtype.ext u) (Subtype.ext v)⟩

lemma sum_two {m} (M : Label (s.D m)) (u v : Tor → ℂ) :
    (∑ᶠ N : Lift M, u (spot N.val (k.P _)) * v (spot N.val (s.Q _))) =
      (∑ᶠ x : Division p (spot M (k.P m)), u x) * ∑ᶠ y : Division p (spot M (s.Q m)), v y := by
  refine (finsum_comp_equiv (Equiv.ofBijective _ (two_bij k M))
    (f:=fun z => u z.1 * v z.2)).trans ?_
  let := Fintype.ofFinite (Division p (spot M (k.P m)))
  let := Fintype.ofFinite (Division p (spot M (s.Q m)))
  simp_rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]


def heat (M : Label (s.D (a+j))) :=
  (fore k f).weight G M * (aft t f).weight G M

def blur (M : Label (s.D (a+j))) (τ : ℍ) :=
  (fore k f).haze τ (spot M (k.P _)) * (aft t f).haze τ (spot M (s.Q _))

lemma mists_heat (M : Label (s.D (a+j))) :
    Mists Φ (s.D (a+j)) (blur k f M) (heat k f G M) :=
  ((fore k f).haze_weight G M).mul ((aft t f).haze_weight G M)

lemma blur_trace (M : Label (s.D (a+j))) (τ : ℍ) :
    (∑ᶠ N : Lift M, blur k f (j:=j+1) N.val τ) = p.val ^ 2 * blur k f M τ := by
  refine (sum_two k M _ _).trans ?_
  refine (congrArg₂ (· * ·) ((fore k f).haze_trace τ M) ((aft t f).haze_trace τ M)).trans ?_
  simp only [fore,aft,blur]
  ring

lemma heat_trace (M : Label (s.D (a+j))) :
    (∑ᶠ N : Lift M, heat k f G (j:=j+1) N.val) =
      p.val ^ 2 * Rift.pull (NeZero.pos p.val) (heat k f G M) := by
  let := Fintype.ofFinite (Lift M)
  rw [finsum_eq_sum_of_fintype]
  refine (Mists.sum Finset.univ (f := fun N : Lift M => blur k f (j:=j+1) N.val)
    (a := fun N => heat k f G (j:=j+1) N.val) (fun N _ => mists_heat k f G (j:=j+1) N.val)).unique ?_
  have h := (mists_heat k f G M).pull (NeZero.pos p.val)
    (D':=s.D (a+(j+1))) ((s.succ _).trans (mul_comm ..))
  refine (((MistsNat p.val).pow 2).mul h).cong (fun τ => ?_)
  simpa only [finsum_eq_sum_of_fintype] using (blur_trace k f M τ).symm

variable {B : Balcony Φ s a J}

def weight (i : B.I j) := (fore k f).w G i * (aft t f).w G i

lemma weight_heat (i : B.I j) :
    weight k f G i = sip j (heat k f G i.val) := by rw [heat,map_mul]; rfl

lemma weight_trace (i : B.I j) :
    (∑ᶠ y : {y : B.I (j+1) // lower y = i}, weight k f G y.val)
      = p.val ^ 2 * weight k f G i := by
  simp_rw [weight_heat]
  refine (finsum_comp_equiv (next i)
    (f := fun N : Lift i.val => sip (j+1) (heat k f G (j:=j+1) N.val))).trans ?_
  rw [← map_finsum _ (Set.toFinite _)]
  exact (congrArg (sip (j+1)) (heat_trace k f G i.val)).trans (by
    rw [map_mul,map_pow,map_natCast,sip_pull])

end Trace

section Permute

variable {B : Balcony Φ s a J}

local notation "L" => s.D (a+j)

lemma rotate (k : Kite t) (n m : ℕ) (cn : n.Coprime L) (cm : m.Coprime L)
    (hn : ∀ P : Tile (s.D a), n • P = P) (hm : ∀ P : Tile (s.D a), m • P = P) :
    ∃ π : Equiv.Perm (B.I j),
      (∀ (g : J) i, π (g • i) = g • π i) ∧
      (∀ i, spot (π i).val (k.P _) = n • spot i.val (k.P _)) ∧
      (∀ i, spot (π i).val (s.Q _) = m • spot i.val (s.Q _)) ∧
      (∀ i, ink i = (n*m : ℕ) * ink (π i)) := by

  let P := k.P (a+j)
  let Q := s.Q (a+j)
  have d := Nat.le_add_right a j
  have step (i : B.I j) :
      ∃ y : B.I j, display y.val P = n • display i.val P ∧
        display y.val Q = m • display i.val Q := by
    obtain ⟨N,z,x,y⟩ := k.lift_both d B.M (n • display i.val P) (m • display i.val Q)
      (by dsimp [P]; rw [map_nsmul,hn,redTile_display,k.P_down d,i.base])
      (by dsimp [Q]; rw [map_nsmul,hm,redTile_display,s.Q_down d,i.base])
    exact ⟨⟨N,z⟩,x,y⟩
  choose h u v using step

  have uniq {i z : B.I j} (x : display i.val P = display z.val P)
      (y : display i.val Q = display z.val Q) : i = z :=
    I.ext (k.lift_unique d (i.base.trans z.base.symm) x y)

  have cancel {l : ℕ} (c : l.Coprime L) {x y : Tile L} (xy : l • x = l • y) : x = y :=
    sub_eq_zero.mp <| by_contradiction (fun z => tile_ne c z (by rw [smul_sub,xy,sub_self]))
  have inj : Function.Injective h := by
    intro i z hi
    apply uniq
    · apply cancel cn; rw [← u,← u,hi]
    · apply cancel cm; rw [← v,← v,hi]


  have eqv (g : J) (i) : h (g • i) = g • h i := by
    apply uniq
    · rw [u,smul_val,smul_val,display_mul,display_mul,u,map_nsmul]
    · rw [v,smul_val,smul_val,display_mul,display_mul,v,map_nsmul]
  have x (i) : spot (h i).val P = n • spot i.val P :=
    (congrArg (mark L) (u i)).trans (map_nsmul ..)
  have y (i) : spot (h i).val Q = m • spot i.val Q :=
    (congrArg (mark L) (v i)).trans (map_nsmul ..)
  exact ⟨Equiv.ofBijective h ⟨inj,Finite.surjective_of_injective inj⟩,
    eqv,x,y,fun i => ink_shift_pair k _ _ (x i) (y i)⟩

variable (k : Kite t) (f : Flute s a) (G : Goblet Φ s)

lemma shift₁ : Shift J (fore k f).cost ink ((fore k f).u G : B.I j → _)
    ((fore k f).v G) ((aft t f).u G) := by
  obtain ⟨π,e,x,y,z⟩ := rotate (B:=B) k f.k 1 (f.coprime j) (Nat.coprime_one_left _) f.scale
    (fun _ => one_smul ℕ _)
  simp only [one_smul] at y
  simp only [mul_one] at z
  exact (fore k f).shift G _ π e x (fun i => (aft t f).u_eq G (y i)) z


lemma shift₂ : Shift J (aft t f).cost ink ((aft t f).u G : B.I j → _)
    ((aft t f).v G) ((fore k f).v G) := by
  obtain ⟨π,e,x,y,z⟩ := rotate (B:=B) k 1 f.k (Nat.coprime_one_left _) (f.coprime j)
    (fun _ => one_smul ℕ _) f.scale
  simp only [one_smul] at x
  simp only [one_mul] at z
  exact (aft t f).shift G _ π e y (fun i => (fore k f).v_eq G (x i)) z

end Permute

/-! ## Assembly -/

variable (k : Kite t) (f : Flute s a) (G : Goblet Φ s) (B : Balcony Φ s a J)

def center : Sea p := algebraMap _ _ (heat k f G (j:=0) B.M)

def loom : Loom J (s.D a) (center k f G B) where
  ne := NeZero.ne _
  dvd := s.prime _
  I := B.I
  bottom := ⟨inferInstance⟩
  near := near
  cyclo h := (stabilizer h).1
  toric h := (stabilizer h).2
  weight := weight k f G
  bound i := by
    rw [weight,norm_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) ((fore k f).bound G i)) ((aft t f).bound G i)
  smul_weight g i := by rw [weight,weight,smul_mul',Bough.w_smul,Bough.w_smul]
  base i := by rw [weight_heat,sip_zero,bottom]; rfl
  lower := lower
  lower_smul := lower_smul
  trace := weight_trace k f G


def row (r : Bough s a) (j : ℕ) :
    ShuttleRow Φ (loom k f G B) j where
  u := r.u G
  units := r.units G
  v := r.v G
  adjusted := r.adjusted G
  x := clock (r.P _)
  clocks := clocks _
  s := pitch (r.P _)
  slope := slope _
  slope_smul := pitch_smul _
  d := r.w G
  bound := r.bound G
  smul_d := r.w_smul G
  vertical := r.vertical G

def shuttle (j : ℕ) :
    Shuttle Φ (loom k f G B) j (fore k f).cost (aft t f).cost where
  P := row k f G B (fore k f) _
  Q := row k f G B (aft t f) _
  ink := ink
  shift₁ := shift₁ k f G
  shift₂ := shift₂ k f G
  weight _ := rfl
  z := z
  primitive := primitive
  smul_z := smul_z
  ink_spec := ink_spec
  det := det k


/-- Laurent coefficient function relative to dlog S. -/
def vow (M : Label (s.D a)) : Rift p :=
  ((s.D a : Cp p)⁻¹) • (G.d t.l (k.P a) M * G.d t.r (s.Q a) M)

lemma vow_mul (M : Label (s.D a)) :
    s.D a * vow k G M = G.d t.l (k.P a) M * G.d t.r (s.Q a) M := by
  rw [← map_natCast (algebraMap (Cp p) (Rift p)),← Algebra.smul_def,vow]
  exact smul_inv_smul₀ (NeZero.ne _) _

lemma centered :
    center k f G B = s.D a * (fore k f).cost * (aft t f).cost *
      algebraMap _ (Sea p) (vow k G B.M) := by
  have h : heat k f G (j:=0) B.M =
      s.D a * (fore k f).cost * (aft t f).cost * vow k G B.M := by
    rw [heat,Bough.base,Bough.base]
    rw [show (s.D a : Rift p) * _ * _ * _ =
      (fore k f).cost * (aft t f).cost * (s.D a * vow k G B.M) from by ring, vow_mul]
    simp only [fore,aft]
    ring
  rw [center,h,map_mul,map_mul,map_mul,map_natCast,map_natCast,map_natCast]

end Willow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
