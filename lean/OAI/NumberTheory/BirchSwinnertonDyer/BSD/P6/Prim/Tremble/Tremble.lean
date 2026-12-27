module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Breath
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.BowModel.Closeness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Thetas

/-!
# Variation of theta
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open Filter Topology _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

namespace Tremble

section abstract
variable {L : Type} [NormedField L] {X : Type}
    (v : ℕ → L)
    (S : ℕ → X → X) (k : L)

structure Varies (f g : X → L) (d : ℝ) : Prop where
  pos : 0 < d
  size (x) : ‖f x‖ = d
  close : Tendsto (fun t : ℕ × X => f (S t.1 t.2) / f t.2) (atTop ×ˢ ⊤) (𝓝 1)
  lim (x) : Tendsto (fun n => (f (S n x) / f x - 1) / v n) atTop (𝓝 (g x * k))

variable {v S k} {f g f' g' : X → L} {d d' : ℝ}

lemma Varies.tendsto (h : Varies v S k f g d) (x : X) :
    Tendsto (fun n => f (S n x) / f x) atTop (𝓝 1) :=
  h.close.comp (tendsto_id.prodMk tendsto_top)

lemma Varies.ne (h : Varies v S k f g d) (x : X) : f x ≠ 0 :=
  norm_pos_iff.mp (h.pos.trans_eq (h.size x).symm)

lemma Varies.div (h : Varies v S k f g d) (h' : Varies v S k f' g' d') :
    Varies v S k (fun x => f x / f' x) (fun x => g x - g' x) (d/d') where
  pos := div_pos h.pos h'.pos
  size x := by rw [norm_div,h.size,h'.size]
  close := by
    have ht := h.close.div h'.close one_ne_zero
    rw [div_one] at ht
    exact ht.congr (fun _ => div_div_div_comm ..)
  lim x := by
    have ht := ((h.lim x).sub (h'.lim x)).div (h'.tendsto x) one_ne_zero
    rw [← sub_mul,div_one] at ht
    refine ht.congr (fun n => ?_)
    rw [Pi.div_apply, ← sub_div, sub_sub_sub_cancel_right, div_right_comm,
      ← div_sub_one (div_ne_zero (h'.ne _) (h'.ne x)), div_div_div_comm]

lemma Varies.mul (h : Varies v S k f g d) (h' : Varies v S k f' g' d') :
    Varies v S k (fun x => f x * f' x) (fun x => g x + g' x) (d*d') where
  pos := mul_pos h.pos h'.pos
  size x := by rw [norm_mul,h.size,h'.size]
  close := by
    have ht := h.close.mul h'.close
    rw [mul_one] at ht
    exact ht.congr (fun _ => div_mul_div_comm ..)
  lim x := by
    have ht := ((h.lim x).mul (h'.tendsto x)).add (h'.lim x)
    rw [mul_one, ← add_mul] at ht
    refine ht.congr (fun n => ?_)
    rw [mul_div_mul_comm]
    ring

lemma varies_prod {ι : Type} (s : Finset ι) (f g : ι → X → L)
    (h : ∀ i ∈ s, Varies v S k (f i) (g i) 1) :
    Varies v S k (fun x => ∏ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨one_pos,by simp,?_,?_⟩ <;> simp [tendsto_const_nhds]
  | insert i s ne ih =>
    simp_rw [Finset.prod_insert ne,Finset.sum_insert ne]
    simpa using (h i (Finset.mem_insert_self ..)).mul (ih <|
      fun j hj => h j (Finset.mem_insert_of_mem hj))
end abstract

open scoped LocalNorm
open Song
variable [Palette] (p : Primes) {K : Type} [NontriviallyNormedField K] [LocalFld K]
    {e : Qa →+* AlgebraicClosure K} {u : Gauss ℤ}
    (h : Covered e (feathers u))
    {P : refE.pts K} {v : K}
    (hp : refE.extend K _ P ∈ fogA h.good)
    (hv : Stirs p e P v) (w : Gauss ℤ)

local notation "Ka" => AlgebraicClosure K
local notation "extPts" => refE.extend K Ka
local notation "j" => RingHom.toRatAlgHom e
local notation "N" => gNorm u
local notation "H" => fogA h.good
local notation "X" => {x // N • x ∉ H}
local notation "Z" => cmEt j w (extPts P)
local notation "t" => fun n : ℕ => (p.val:Ka)^n
local notation "k" => (e (gEmbed w) * algebraMap K Ka v)

def shift (hp : extPts P ∈ H) (n : ℕ) (x : X) : X :=
  ⟨x.val + (p.val ^ n) • Z, by
    rw [smul_add]
    obtain ⟨i,hi⟩ := h.sits
    have hz := (H).nsmul_mem ((H).nsmul_mem (cm_mem _ hi hp w) (p.val ^ n)) N
    rw [(H).add_mem_cancel_right hz]
    exact x.prop⟩

variable [NormedAlgebra ℚ_[p] K]
local notation "S" => shift p h w hp

include hv

private lemma featherVaries (hu : u ≠ 0) (b : refE.pts Qa) (hb : b ∈ feathers u) :
    Varies t S k (fun x => wing (refE.mapPts j b) x.val)
      (fun x => dwing (refE.mapPts j b) x.val) 1 := by
  obtain ⟨T,eq⟩ := h.desc _ hb
  rw [←eq]
  have hf := feather hu j hb
  rw [←eq] at hf
  have hn : T ≠ 0 := fun he => hf.1 (by rw [he,map_zero])
  have hd : N • T = 0 := by
    apply refE.extend_injective K Ka
    rw [map_nsmul,map_zero]
    nth_rw 1 [←gNorm_star u,← cmEt_pair j]
    rw [star_star,hf.2,map_zero]
  obtain ⟨d,pos,sz⟩ := BowModel.stable_size h.good hn hd
  have aux (U) (hnU : N • U = (0:refE.pts Ka)) :
      Varies t S k (fun x => bevel (extPts T) (x.val+U))
        (fun x => dbevel (extPts T) (x.val+U)) d := by
    have ny (x : X) : N • (x.val + U) ∉ H := by rw [smul_add,hnU,add_zero]; exact x.prop
    have size (x : X) : ‖bevel (extPts T) (x.val+U)‖ = d := by
      rw [bevel,x_extend]; exact sz _ (ny x)
    have eX (n : ℕ) (x : X) :
        (S n x).val+U = x.val+U+(p.val ^ n) • Z := add_right_comm ..
    refine ⟨pos,size,Metric.tendsto_nhds.mpr (fun ε hε => ?_),fun x => ?_⟩
    · obtain ⟨i,hi⟩ := h.sits
      have hu := BowModel.stable_close h.good hn hd p (cmLoc i w P)
        ((hi.cm _ _).symm ▸ cm_mem _ hi hp w) _ hε
      filter_upwards [tendsto_fst.eventually hu] with ⟨n,x⟩ hx
      rw [dist_eq_norm,eX,bevel,bevel,x_extend,hi.cm]
      exact hx _ (ny x)
    · have lim := hv w (x.val+U) (fun he => ny x (by rw [he,smul_zero]; exact (H).zero_mem))
      rw [dbevel,div_mul_eq_mul_div]
      refine (lim.div_const _).congr (fun n => ?_)
      have hx := norm_pos_iff.mp (pos.trans_eq (size x).symm)
      rw [eX,div_sub_one hx,bevel,bevel,sub_sub_sub_cancel_right,div_right_comm]
  have he : N • extPts T = 0 := by rw [←map_nsmul,hd,map_zero]
  have he' : N • (2:ℕ) • extPts T = 0 := by rw [smul_comm,he,smul_zero]
  have h' := (aux _ he').div (aux _ he)
  rw [div_self pos.ne'] at h'
  exact h'

lemma thetaVaries (hu : u ≠ 0) :
    Varies t S k (fun x => theta u j x.val) (fun x => dtheta u j x.val) 1 :=
  varies_prod _ _ _ (featherVaries p h hp hv w hu)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Tremble
