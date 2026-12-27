module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Lot.Lot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Smooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CohomCharacter

/-!
# The ordinary Coleman-type map

The samples are those of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Samples`. Sending characters to the Iwasawa algebra using the conjugate samples.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Mail
open BSDSpec.Kato BSDSpec.Mazur
open Nat (Primes)
open Common

variable {p : Primes} {α : Z p} {t : Basin p}

structure Ready (α : Z p) (t : Basin p) : Prop where
  unit : IsUnit α
  first : (α : K p) - 1 ≠ 0
  safe : p.val - (α : K p) - 0 ≠ 0
  earns : Earns (α : K p) 0 t

/-- Pile using only positive levels. -/
def shelf (α : Z p) :=
  Submodule.span (Z p) {y | ∃ n b, sample (α : K p) 0 (n+1) b = y}

/-- Relating an Iwasawa element to a linear form by the explicit moments on samples. -/
def Link (α : Z p) (f : Forms p) (x : Ω p) : Prop :=
  ∀ n b, f (sample (α : K p) 0 (n+1) b) = (α : K p)^(n+1) * mass (n+1) b x

variable {f g : Forms p} {x y : Ω p}

theorem link_zero : Link α 0 (0 : Ω p) := by intro n b; simp

theorem Link.add (hx : Link α f x) (hy : Link α g y) : Link α (f+g) (x+y) := by
  intro n b; simp [hx n b, hy n b,mul_add]

theorem Link.sub (hx : Link α f x) (hy : Link α g y) : Link α (f-g) (x-y) := by
  intro n b; simp [hx n b, hy n b,mul_sub]

theorem Link.whole (hx : Link α f x) : ∀ z ∈ shelf α, Whole (f z) := by
  let U := LinearMap.range (Algebra.linearMap (Z p) (K p))
  change shelf α ≤ U.comap (f.restrictScalars (Z p))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n,b,rfl⟩
  change Whole (f _)
  rw [hx n b]
  exact ⟨α^(n+1)*mass (n+1) b x,by simp⟩

namespace Ready

variable (h : Ready α t)
include h

theorem ne : (α : K p) ≠ 0 := PadicInt.coe_ne_zero.mpr h.unit.ne_zero

theorem trace :
    ∑ b, sample (α : K p) 0 1 b = ((α : K p) - 1) • sample (α : K p) 0 0 1 := by
  rw [(compatible_sample h.safe).first,add_zero]

theorem right (hx : Link α f x) (hy : Link α f y) : x = y :=
  mass_sep (fun n b => Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ h.ne)
    ((hx n b).symm.trans (hy n b))))

theorem left (hx : Link α f x) (hy : Link α g x) : f = g := by
  refine sample_ext h.safe ?_
  have e (n b) := (hx n b).trans (hy n b).symm
  rintro (_|n) b
  · rw [show sample (α : K p) 0 0 b = sample (α : K p) 0 0 1 from by rw [sample_zero,sample_zero]]
    apply smul_right_injective _ h.first
    beta_reduce
    rw [← map_smul, ← map_smul, ← h.trace,map_sum,map_sum]
    exact Finset.sum_congr rfl (fun b _ => e 0 b)
  · exact e n b

theorem to_form (x : Ω p) : ∃ f, Link α f x := by
  let pos (n : ℕ) (b : Deck p (n+1)) := (α : K p)^(n+1) * mass (n+1) b x
  let v : ∀ n, Deck p n → K p
    | 0, _ => (∑ b, pos 0 b) / ((α : K p) - 1)
    | n+1, b => pos n b
  have hv : Compatible (α : K p) 0 v := by
    constructor
    · rw [add_zero, smul_eq_mul]
      exact (mul_div_cancel₀ _ h.first).symm
    · intro n b
      rw [zero_smul,add_zero,smul_eq_mul]
      change ∑ c with drop (n+1) c = b, pos (n+1) c = _ * pos n b
      unfold pos
      rw [← Finset.mul_sum,← PadicInt.coe_sum,mass_drop,pow_succ',mul_assoc]
  obtain ⟨f,hf⟩ := hv.takes h.safe
  exact ⟨f, fun n b => hf (n+1) b⟩

theorem of_char (ℓ : t.Ch) : ∃ x, Link α (t.read ℓ) x := by
  have values (n b) :
      ∃ c : Z p, t.read ℓ (sample (α : K p) 0 (n+1) b) = (α : K p)^(n+1) * c := by
    obtain ⟨z,hz⟩ := t.read_whole ℓ (h.earns.1 (sample_pile _ _ (n+1) b))
    obtain ⟨c,hc⟩ := (h.unit.pow (n+1)).dvd (a := z)
    exact ⟨c,by rw [← hz,hc]; simp⟩
  choose v hv using values
  obtain ⟨x,hx⟩ := mass_limit v (by
    intro n b
    apply Subtype.ext
    apply mul_left_cancel₀ (pow_ne_zero (n+1+1) h.ne)
    rw [PadicInt.coe_sum,Finset.mul_sum]
    simp only [← hv]
    rw [← map_sum,(compatible_sample h.safe).next,zero_smul,add_zero,map_smul,hv,smul_eq_mul,pow_succ' _ (n+1),
      mul_assoc])
  exact ⟨x,fun n b => by rw [hx]; exact hv n b⟩

@[no_expose] def dispatch : t.Ch →+ Ω p where
  toFun ℓ := (h.of_char ℓ).choose
  map_zero' := h.right (h.of_char 0).choose_spec (by rw [map_zero]; exact link_zero)
  map_add' ℓ m := h.right (h.of_char _).choose_spec (by
    rw [map_add]; exact (h.of_char ℓ).choose_spec.add (h.of_char m).choose_spec)

theorem link_dispatch (ℓ : t.Ch) : Link α (t.read ℓ) (h.dispatch ℓ) :=
  (h.of_char ℓ).choose_spec

theorem dispatch_winds (a : A p) (ℓ : t.Ch) :
    h.dispatch (dualWinds t.path a ℓ) = lab a * h.dispatch ℓ := by
  refine h.right (h.link_dispatch _) (fun n b => ?_)
  rw [t.read_dual, sample_spin, h.link_dispatch _ n, mul_comm (lab a), mass_mul_lab]

def post : t.Ch →ₗ[Λ p] Ω p :=
  { h.dispatch with map_smul' := send_Ω t _ h.dispatch_winds }

theorem link (ℓ : t.Ch) : Link α (t.read ℓ) (h.post ℓ) := h.link_dispatch ℓ

theorem winds (a : A p) (ℓ : t.Ch) :
    h.post (dualWinds t.path a ℓ) = lab a * h.post ℓ := h.dispatch_winds a ℓ

theorem kernel (ℓ : t.Ch) (he : h.post ℓ = 0) : ℓ = 0 := by
  have z := h.left (h.link ℓ) (he.symm ▸ link_zero)
  ext x
  obtain ⟨y,rfl⟩ := t.surj x
  rw [← t.read_val,z,LinearMap.zero_apply,map_zero,char_zero]

open Lot

omit h in
theorem shelf_pile : shelf α ≤ pile (α : K p) 0 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨n,b,rfl⟩
  exact sample_pile _ _ _ _

theorem co_zero : co t.floor (shelf α) ≠ 0 := by
  rw [← co_mul shelf_pile h.earns.1]
  refine mul_ne_zero ?_ h.earns.2
  have hn : α - 1 ≠ 0 := PadicInt.coe_ne_zero.mp (by simpa using h.first)
  obtain ⟨k,c,hc⟩ := dvd_power hn
  have hp := pow_ne_zero k p.property.ne_zero
  let z := sample (α : K p) 0 0 1
  have hz : (α - 1) • z ∈ shelf α := by
    rw [← IsScalarTower.algebraMap_smul (K p),map_sub,map_one]
    change ((α : K p) - 1) • z ∈ shelf α
    rw [show z = sample (α : K p) 0 0 1 from rfl, ← h.trace]
    exact sum_mem (fun b _ => Submodule.subset_span ⟨0,b,rfl⟩)
  refine ne_zero_of_dvd_ne_zero hp (cyclic _ _ z _ hp ?_ (pile_le _ _ ?_))
  · rw [← Nat.cast_smul_eq_nsmul (Z p),Nat.cast_pow,hc,mul_comm,mul_smul]
    exact (shelf α).smul_mem c hz
  · rintro (_ | n) b
    · have e : sample (α : K p) 0 0 b = z := by rw [sample_zero,show z = sample (α : K p) 0 0 1 from rfl,sample_zero]
      rw [e]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨n,b,rfl⟩)

theorem cokernel : Finite (Ω p ⧸ h.post.range) := by
  let N := (shelf α).toAddSubgroup.addSubgroupOf t.floor.toAddSubgroup
  have hv : Finite (t.floor.toAddSubgroup ⧸ N) := Nat.finite_of_card_ne_zero h.co_zero
  let q := h.post.range.mkQ
  have build (y : Ω p ⧸ h.post.range) :
      ∃ x, q x = y ∧ ∃ f, Link α f x ∧ ∃ g : QModZ.Dual (t.floor.toAddSubgroup ⧸ N),
        ∀ z : t.floor.toAddSubgroup, g (QuotientAddGroup.mk z) = QModZ.ofPadic (f z) := by
    obtain ⟨x,rfl⟩ := h.post.range.mkQ_surjective y
    obtain ⟨f,hf⟩ := h.to_form x
    let r := QModZ.ofPadic.comp (f.toAddMonoidHom.comp t.floor.toAddSubgroup.subtype)
    exact ⟨x,rfl,f,hf,
      QuotientAddGroup.lift N r (fun z hz => (ofPadic_zero _).mpr (hf.whole z hz)),fun z => rfl⟩
  choose x qx f hf g hg using build
  refine Finite.of_injective g (fun a b he => ?_)
  obtain ⟨ℓ,hℓ⟩ := t.read_onto (f a - f b) (fun z hz => by
    have e := ((hg a ⟨z,hz⟩).symm.trans (DFunLike.congr_fun he _)).trans (hg b ⟨z,hz⟩)
    exact (ofPadic_zero _).mp ((map_sub ..).trans (sub_eq_zero.mpr e)))
  have hl := h.right (h.link ℓ) (hℓ.symm ▸ (hf a).sub (hf b))
  rw [← qx a,← qx b, ← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨ℓ,hl⟩

def measure (k : ℕ) : Measure t k where
  U := ⊤
  stable := fun _ _ _ => trivial
  mark := (cut k).toLinearMap.comp h.post
  winds := by
    intro a ℓ
    change cut k (h.post _) = _ * cut k (h.post ℓ)
    rw [h.winds,map_mul,cut_lab]
  seen := by
    intro ℓ he
    rw [show ℓ = 0 from by ext x; exact he x trivial,map_zero]
  detects := by
    intro ℓ he x _
    change cut k (h.post ℓ) = 0 at he
    have eq := send_coin t _ h.winds k ℓ
    rw [he,map_zero] at eq
    exact DFunLike.congr_fun (h.kernel _ eq) x
  factor := 1
  reaches := by
    apply reaches_one
    have := h.cokernel
    let f := (cut (p := p) k).toLinearMap
    let J := (f.comp h.post).range
    have le : h.post.range ≤ J.comap f := by rintro _ ⟨x,rfl⟩; exact ⟨x,rfl⟩
    apply Finite.of_surjective (Submodule.mapQ _ _ f le)
    intro y
    obtain ⟨x,rfl⟩ := J.mkQ_surjective y
    exact ⟨h.post.range.mkQ (stem x),congrArg J.mkQ (cut_stem k x)⟩

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Mail
