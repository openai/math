module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Pairs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Descent Two
open Nat (Primes)

abbrev Bits := ZMod 2 × ZMod 2
abbrev Marks (S : Finset Primes) := S → Bits

def both (p : Primes) : XY →+ Bits :=
  ((parity p).prodMap (parity p)).comp (Sq.pairMap (algebraMap ℚ _))

def marks (S : Finset Primes) : XY →+ Marks S :=
  AddMonoidHom.pi (fun p : S => both p)

def dy : XY →+ Sq ℚ_[2] × Sq ℚ_[2] := Sq.pairMap (algebraMap ℚ _)

def block (p : Primes) (b : Bits) : XY := b.1.val • left p + b.2.val • right p

lemma both_block (p q : Primes) (b : Bits) :
    both p (block q b) = if p = q then b else 0 := by
  simp only [block,map_add,map_nsmul,both,AddMonoidHom.coe_comp,Function.comp_apply,
    Sq.pairMap_apply,left,right,map_zero,Sq.map_sc,map_natCast]
  by_cases h : p = q
  · subst q
    ext <;> simp [parity_nat]
  · have nd := mt (prime_dvd (p:=p) (q:=q)).mp h
    ext <;> simp [h,parity_nat,padicValNat.eq_zero_of_not_dvd nd]

variable {S : Finset Primes}

def blocks (m : Marks S) : XY := ∑ p : S, block p (m p)

lemma marks_blocks (m : Marks S) : marks S (blocks m) = m := by
  funext p
  change both p (blocks m) = _
  simp [blocks,both_block]

variable (d : ℕ) [NeZero d]

def tor (b : Bits) : (E d).pts ℚ := b.1.val • D d ℚ + b.2.val • Dplus d ℚ

def code (w : Marks S × Bits) : XY := blocks w.1 + pair d ℚ (tor d w.2)

namespace Pattern

variable {d} (s : Pattern d S)
include s

omit [NeZero d] in
lemma dy_blocks (m : Marks S) : dy (blocks m) = 0 := by
  rw [blocks,map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [block,map_add,map_nsmul]
  ext <;> simp [dy,Sq.pairMap_apply,left,right,s.zero p.property]

lemma blocks_mem (m : Marks S) : blocks m ∈ sel d := by
  refine AddSubgroup.sum_mem _ (fun p _ => ?_)
  exact add_mem (nsmul_mem (s.pairs p.property).1 _) (nsmul_mem (s.pairs p.property).2 _)

lemma code_mem (w : Marks S × Bits) : code d w ∈ sel d :=
  add_mem (s.blocks_mem _) (pair_mem_sel _ _)

omit s [NeZero d] in
private lemma bits_inj {G : Type} [AddCommGroup G] {x y : G}
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) (nz : x+y ≠ 0) :
    Function.Injective (fun b : Bits => b.1.val • x + b.2.val • y) := by
  rintro ⟨i,j⟩ ⟨k,l⟩
  have cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl <;>
    rcases cases k with rfl|rfl <;> rcases cases l with rfl|rfl <;>
    simp [ZMod.val_one,nx,ny,ne,nz,Ne.symm nx,Ne.symm ny,Ne.symm ne,Ne.symm nz]

lemma code_inj : Function.Injective (code (S:=S) d) := by
  have nz (n : ℤ) (h : n ∣ 2) (hn : n ≠ 1) := mt (independent h).1 hn
  have nx : sc (-1 : ℚ_[2]) ≠ 0 := by simpa using nz (-1) (by decide) (by decide)
  have ny : sc (2 : ℚ_[2]) ≠ 0 := by simpa using nz 2 (by decide) (by decide)
  have nxy : sc (-1 : ℚ_[2]) + sc 2 ≠ 0 := by
    rw [← sc_mul (by norm_num) (by norm_num)]
    simpa using nz (-2) (by decide) (by decide)
  rintro ⟨m,b⟩ ⟨t,c⟩ (e : blocks m + pair d ℚ (tor d b) = blocks t + pair d ℚ (tor d c))
  have h := congrArg dy e
  simp only [map_add,s.dy_blocks,zero_add,tor,map_nsmul,pair_D,pair_Dplus] at h
  obtain rfl : b = c := by
    apply bits_inj nx ny (mt (Sq.add_eq_zero _ _).mpr nxy) nxy
    simpa [dy,Sq.pairMap_apply,s.at_two] using congrArg Prod.fst h
  have := congrArg (marks S) (add_right_cancel e)
  rw [marks_blocks,marks_blocks] at this
  rw [this]

private lemma clean {x : XY} (hx : x ∈ sel d) (m : marks S x = 0) :
    (dy x = 0 → x = 0) ∧ (dy x).1 ≠ sc 5 := by
  have val (p : Primes) (hp : ¬ p.val ∣ 2) : both p x = 0 := by
    by_cases h : p ∈ S
    · exact congrFun m ⟨p,h⟩
    have o : p.val ≠ 2 := fun e => hp (dvd_of_eq e)
    have nd : ¬ p.val ∣ d := by rw [s.bad]; simp [o,h]
    have nd' : ¬ p.val ∣ 2*d := by rw [p.prop.dvd_mul]; simp [hp,nd]
    have i := ((mem_sel d _).mp hx).1 p
    exact Prod.ext (im_parity1 d p nd i) (im_parity2 d p nd' i)
  obtain ⟨a,ea,_,da⟩ := supported x.1 2 (fun p h => congrArg Prod.fst (val p h))
  obtain ⟨b,eb,_,db⟩ := supported x.2 2 (fun p h => congrArg Prod.snd (val p h))
  simp only [dy,Sq.pairMap_apply,ea,eb,Sq.map_sc,map_intCast]
  refine ⟨fun h => ?_,(independent da).2⟩
  have := (independent da).1 (congrArg Prod.fst h)
  have := (independent db).1 (congrArg Prod.snd h)
  subst a b
  ext <;> simp [ea,eb]

private lemma miss {x : XY} (hx : x ∈ sel d) : (dy x).1 ≠ sc 5 := by
  have := (s.clean (sub_mem hx (s.blocks_mem (marks S x))) (by rw [map_sub,marks_blocks,sub_self])).2
  rwa [map_sub,s.dy_blocks,sub_zero] at this

private lemma upper : Nat.card (sel d) ≤ Nat.card (Marks S × Bits) := by
  let U := (sel d).map dy
  have le : U ≤ im d ℚ_[2] := by
    rintro _ ⟨x,hx,rfl⟩
    exact ((mem_sel d _).mp hx).1 ⟨2,Nat.prime_two⟩
  have ne : U ≠ im d ℚ_[2] := by
    intro e
    obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp s.five
    have yn : y ≠ 0 := by
      rintro rfl
      have : (5:ℤ)^3-(d:ℤ)^2*5 = (0:ℤ)^2 := by exact_mod_cast hy
      have := congrArg (Int.cast : ℤ → ZMod 8) this
      push_cast at this
      rw [s.residue] at this
      revert this
      decide
    have h := pair_mem_im d _ (pt d 5 y hy.symm)
    rw [← e,pair_ne _ _ _ (by simpa),x_pt] at h
    obtain ⟨x,hx,eq⟩ := h
    exact s.miss hx (congrArg Prod.fst eq)
  have n : Nat.card (im d ℚ_[2]) = 8 :=
    (card_im_padic d ⟨2,Nat.prime_two⟩).trans (_root_.ite_eq_left rfl)
  have := Nat.finite_of_card_ne_zero (n.trans_ne (by decide))
  have dvd := AddSubgroup.card_dvd_of_le le
  have lt := lt_of_not_ge (mt (AddSubgroup.eq_of_le_of_card_ge le) ne)
  rw [n] at dvd lt
  have bound : Nat.card U ≤ Nat.card Bits := by
    have b : Nat.card Bits = 4 := by simp [Bits]
    rw [b]
    interval_cases Nat.card U <;> omega
  have nz : Nat.card U ≠ 0 := fun e => by rw [e] at dvd; revert dvd; decide
  have := Nat.finite_of_card_ne_zero nz
  let f (x : sel d) : Marks S × U :=
    (marks S x.val, ⟨dy x.val,x.val,x.property,rfl⟩)
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact (s.clean (sub_mem x.property y.property)
      (by rw [map_sub,sub_eq_zero]; exact congrArg Prod.fst e)).1
      (by rw [map_sub,sub_eq_zero]; exact congrArg (fun z => z.2.val) e)
  refine (Nat.card_le_card_of_injective f inj).trans ?_
  rw [Nat.card_prod,Nat.card_prod]
  exact Nat.mul_le_mul_left _ bound

lemma exact_descent :
    Nat.card (sel d) = 4^S.card * 4 ∧
    ∀ x ∈ sel d, ∃ w : Marks S × Bits, code d w = x := by
  let f (w : Marks S × Bits) : sel d := ⟨code d w,s.code_mem _⟩
  have inj : Function.Injective f := fun _ _ e => s.code_inj (congrArg Subtype.val e)
  have bij := inj.bijective_of_nat_card_le s.upper
  constructor
  · rw [← Nat.card_eq_of_bijective f bij]
    simp [Marks,Bits]
  intro x hx
  obtain ⟨w,e⟩ := bij.2 ⟨x,hx⟩
  exact ⟨w, congrArg Subtype.val e⟩

/-- The odd pairs themselves freely generate Sha[2] in rank zero. -/
lemma independent_sha (r : (E d).rank = 0) :
    Function.Bijective (fun m : Marks S => toSha d ⟨blocks m,s.blocks_mem _⟩) := by
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro c
    obtain ⟨x,rfl⟩ := toSha_surjective d c
    obtain ⟨⟨m,b⟩,e⟩ := s.exact_descent.2 x.val x.property
    use m
    rw [eq_comm, ← sub_eq_zero, ← map_sub,toSha_eq_zero]
    change x.val - blocks m ∈ _
    rw [← e]
    refine ⟨tor d b,?_⟩
    simp [code]
  · have n := card_sel d
    rw [s.exact_descent.1,card_im,r,pow_zero,one_mul] at n
    have : Nat.card (Marks S) = 4^S.card := by simp [Marks,Bits]
    omega

end Pattern

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
