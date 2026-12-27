module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Drape.Meshwork

/-!
# Decoder reported discrepancy

Factor the would-be reading (of the shortened column against an
integer approximation to the row) as

* an expression (our Y response!) factoring through the contrasts
  from Crossing,
* plus slack terms,
* minus the δ corrections in the contrasts.

Assess the error without passing to any infinite-duration limit:
the latter two terms are dim at mesh exponent 2.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Drape

open Hol Y P5.Lie Curtains Spine

variable {V M T : Log.Shape} {σ : Bool} {R : Type*} [Ring R]

section
variable {L : Bridge} {n : ℕ} {c : L.Cloud (t n) σ}
  (q : Sec (View V M T c)) (e : Dyad R L σ)

def tap (f : T) (u : M) (l : letter.obj.ι) (δ : Sec R) : Sec R :=
  e.b.ink (probe q f) *
    (e.b.ink (clickB q f u l) - e.a.ink (clickA q f u l) + mesh n • δ)

def response (l : letter.obj.ι) (δ : T → M → Sec R) : Sec R :=
  ∑ f, ∑ u, tap q e f u l (δ f u) * e.eligible.ink (start q u)

private lemma viaA (f l) :
    e.eligible.ink (slackA q f l) =
      ∑ u, e.a.ink (clickA q f u l) * e.eligible.ink (start q u) := by
  simp only [slackA,map_sum,Dyad.eligible,Bin.ink_mul_restrict]

private lemma viaB (r u l) :
    e.b.ink (slackB q r u l) =
      (∑ v, quant n (co l (r v)) • e.b.ink (stop q v u)) -
      ∑ f, e.b.ink (probe q f) * e.b.ink (clickB q f u l) := by
  simp only [slackB,map_sub,map_sum,map_zsmul,map_mul]

lemma miss_eq (r l δ) :
    miss n (fun v => co l (r v)) (fun v => short q e v) (response q e l δ) =
      ((∑ u, e.b.ink (slackB q r u l) * e.eligible.ink (start q u)) +
        ∑ f, e.b.ink (probe q f) * e.eligible.ink (slackA q f l)) -
      ∑ f, ∑ u, e.b.ink (probe q f) * (mesh n • δ f u) * e.eligible.ink (start q u) := by
  simp only [miss,short,response,tap,mul_add,mul_sub,add_mul,sub_mul,
    viaA,viaB,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.smul_sum]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,← mul_assoc]
  rw [sub_add_eq_sub_sub, sub_sub_eq_add_sub,add_sub_right_comm]
  congr 2
  rw [Finset.sum_comm]
  exact congrArg _ Finset.sum_comm

end

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {p : Nat.Primes} {O : Ops p} {s : Log.Shape} {S : Spine O R s}
  [O.Laws] [O.Complete] [S.Laws]

variable {I : Type*} {n : I → ℕ} {L : I → Bridge} {c : ∀ i, (L i).Cloud (t (n i)) σ}
  {q : ∀ i, Sec (View V M T (c i))} {e : ∀ i, Dyad R (L i) σ}
  {K : ℕ} {r : V → ℂ}

variable (hf : ∀ i, Fine (q i) K r) (h : S.Chill (n := t ∘ n) c e)
include h hf

lemma start_clean (u) :
    S.Pace (pc ∘ n) 1 (fun i => (e i).eligible.ink (start (q i) u)) :=
  (start_pc hf h u).mono (moderate_t.ell.comp n)

lemma probe_base (f) :
    S.Base (d ∘ n) 1 (fun i => (e i).b.ink (probe (q i) f)) :=
  h.b.base_cap (cap_probe hf f)

lemma miss_dim (hs : ∀ i, Size (q i)) (l)
    {δ : I → T → M → Sec R} (hd : ∀ f u, S.Dark n 2 (fun i => δ i f u))
    (hp : ∀ f u, S.Pace (pc ∘ n) 2 (fun i => δ i f u)) :
    S.Dim n 4 2 (fun i => miss (n i) (fun v => co l (r v))
      (fun v => short (q i) (e i) v) (response (q i) (e i) l (δ i))) := by
  simp only [miss_eq]
  have pale (f) : S.Pale n 1 1 (fun i => (e i).b.ink (probe (q i) f)) :=
    h.b.pale (cap_probe hf f)
  refine .sub ((Dim.add (q := 2) (.sum fun u => ?_) (.sum fun f => ?_)).up (by decide))
    (.sum fun f => .sum fun u => ?_)
  · exact (h.b.pale (cap_B hf hs u l)).dim.mul_pale (start_clean hf h u).pale
  · exact (pale f).mul_dim (h.eligible.pale (cap_A hf f l)).dim
  · exact ((pale f).mul_dim ((hd f u).dim (hp f u))).mul_pale (start_clean hf h u).pale

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Drape
