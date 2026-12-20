module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.WidthAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.LitAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.V
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.ModelWidth
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Extend
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Rational
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Thick
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Literal
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Model
import OAI.NumberTheory.RankCircuits.EC.Residue

/-!
# Local base-point-free test and Koszul

At good model places, where size agrees with model coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LitKernel

open Curve AG Space IsLocalRing

section
variable {E : Curve}

/-! ## Lifting a residue point -/

private theorem sq_lift {K : Type} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) (r : V) (s : ResidueField V) (hs : s^2 = residue V r) :
    ∃ y : V, residue V y = s ∧ y^2 = r := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (V.subtype r) (n := 2) (by decide)
  have hzV : z ∈ V := by
    by_cases e : z = 0
    · rw [e]; exact zero_mem _
    rcases V.mem_or_inv_mem z with h|h
    · exact h
    rw [← inv_mul_cancel_left₀ e z, ← sq, hz]
    exact mul_mem h r.property
  let y : V := ⟨z,hzV⟩
  have hy : y^2 = r := V.subtype_injective (by rw [map_pow]; exact hz)
  have : s^2 = (residue V y)^2 := by rw [hs, ← map_pow, hy]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h|h
  · exact ⟨y,h.symm,hy⟩
  exact ⟨-y, by rw [map_neg,h], by rw [neg_sq,hy]⟩

theorem residue_lift {K : Type} [Field K] [IsAlgClosed K]
    (V : ValuationSubring K) (P : E.Proj (ResidueField V)) :
    ∃ Q : E.Proj V, Q.map (residue V) = P := by
  induction P using Proj.cases with
  | zero => exact ⟨0,Proj.map_zero _⟩
  | affine a b h =>
      obtain ⟨x,rfl⟩ := residue_surjective a
      obtain ⟨y,rfl,h'⟩ := sq_lift V (x^3 + E.a*x + E.b) b (by simpa [On] using h)
      exact ⟨.affine x y h',Proj.map_affine ..⟩

variable {p : Nat.Primes} (v : Abs (some p)) [E.Smooth v.V]
local notation "X" => E.powX v.V color

omit [E.Smooth v.V] in
theorem bpf_of_unit {L M : Line (X)} {u t}
    (hu : u ∈ L.sects) (ht : t ∈ M.sects)
    (h : ∀ x : (X) (.self v.V), IsUnit (u x) ∨ IsUnit (t x)) :
    Bpf u t := by
  let k := ResidueField v.V
  have : IsAlgClosed k := OAI.NumberTheory.RankCircuits.EC.residue_closed _
  have : IsLocalHom (algebraMap v.V k) := inferInstanceAs (IsLocalHom (residue v.V))
  rw [bpf_iff_closed_point k hu ht]
  intro y
  choose x hx using fun i => residue_lift v.V (y i)
  let f : (LR.self v.V) →ₐ[v.V] (LR.of v.V k) := Algebra.ofId v.V k
  have he : (X).mapOne f x = y := funext hx
  rw [← he, Kernel.eq_zero_map_iff hu, Ne, Kernel.eq_zero_map_iff ht]
  rcases h x with h|h
  · exact fun hz => ((h.map f).ne_zero hz).elim
  · exact fun _ => (h.map f).ne_zero

/-! ## Width model lines -/

abbrev model (E : Curve) (v : Abs (some p)) [E.Smooth v.V] (W : HMat ℕ) :=
  E.width (kbI.valRestrict v.V) color W

/-- Restrict a model function to KB. -/
abbrev generic : (X).Fn →+* E.world.Fn := (X).extend v.V.subtype

variable {W L M : HMat ℕ}

theorem lift_small {u} (hu : (E.wLine W).Small v u) :
    ∃ s ∈ (model E v W).sects, generic v s = u :=
  (E.width_exists_extend_iff v kbI color W hu.1).mpr hu.2

theorem generic_small {s} (hs : s ∈ (model E v W).sects) :
    (E.wLine W).Small v (generic v s) := by
  have e : (model E v W).base v.V.subtype = E.wLine W := E.base_width ..
  have hm : generic v s ∈ (E.wLine W).sects := by
    rw [← e]
    exact Line.extend_mem _ _ hs
  exact ⟨hm, (E.width_exists_extend_iff v kbI color W hm).mp ⟨s,hs,rfl⟩⟩

private theorem unit_of_size {s} (hs : s ∈ (model E v W).sects)
    {x : (X) (.self v.V)}
    (h : (E.wLine W).size v (generic v s) ((X).mapValue v.V.subtype x) = 1) :
    IsUnit (s x) :=
  (v.V_unit _).mpr ((E.width_size_extend v kbI color W hs x).symm.trans h)

theorem decompose_small [WidthKernel] {s : Finset ℕ}
    (hW : W.Standard True color) (hL : L.Standard True color) (hM : M.Standard True color)
    (hWs : W.On s) (hLs : L.On s) (hMs : M.On s) (hp : (W-L-M).PosDefOn s)
    {u t x} (huS : (E.wLine L).Small v u) (htS : (E.wLine M).Small v t)
    (hb : ∀ y, (E.wLine L).size v u y = 1 ∨ (E.wLine M).size v t y = 1)
    (hxS : (E.wLine W).Small v x) :
    ∃ a b, (E.wLine (W-L)).Small v a ∧ (E.wLine (W-M)).Small v b ∧
      x = u*a + t*b := by
  obtain ⟨u,hu,rfl⟩ := lift_small v huS
  obtain ⟨t,ht,rfl⟩ := lift_small v htS
  obtain ⟨x,hx,rfl⟩ := lift_small v hxS
  have hu' : Bpf u t :=
    bpf_of_unit v hu ht fun _ => (hb _).imp (unit_of_size v hu) (unit_of_size v ht)
  obtain ⟨a,ha,b,hb,e⟩ := WidthKernel.bpf (I := kbI.valRestrict v.V)
    hW hL hM hWs hLs hMs hp hu ht hu' hx
  exact ⟨_,_,generic_small v ha,generic_small v hb,by rw [e,map_add,map_mul,map_mul]⟩

end

theorem pencil [WidthKernel] : LitMult.Pencil where
  cover := by
    intro E s A L M u v hA hL hM hp hu hv hb
    filter_upwards [divFilter.eventually_pos, standard hA.allowed, standard hL.allowed,
      standard hM.allowed, hu,hv,hb] with D hD hAs hLs hMs hu hv hb x hx
    rw [sub_zero] at hx
    have hp' := pos_nat hp (pow_pos hD 2)
    rw [smul_sub, smul_sub] at hp'
    have h := (bpf_iff_point hu hv).mpr fun y hz => (hb y).resolve_left (· hz)
    obtain ⟨a,ha,b,hb,e⟩ := WidthKernel.bpf (I := kbI) hAs hLs hMs
      (on_nat hA.on _) (on_nat hL.on _) (on_nat hM.on _) hp' hu hv h hx
    refine ⟨![a,b], fun j => ?_, ?_⟩
    · rw [dLine, smul_sub]
      fin_cases j
      · exact ha
      · exact hb
    · rw [Pi.one_apply, one_mul, Fin.sum_univ_two]
      exact e
  cover_at := by
    intro E s A L M u v p w hg _ hA hL hM hp hu hv hb
    have := hg.smooth_V w
    filter_upwards [divFilter.eventually_pos, standard hA.allowed, standard hL.allowed,
      standard hM.allowed, hu,hv,hb] with D hD hAs hLs hMs hu hv hb x hx
    rw [sub_zero] at hx
    have hp' := pos_nat hp (pow_pos hD 2)
    rw [smul_sub, smul_sub] at hp'
    obtain ⟨a,b,ha,hb,e⟩ := decompose_small w hAs hLs hMs
      (on_nat hA.on _) (on_nat hL.on _) (on_nat hM.on _) hp' hu hv hb hx
    refine ⟨![a,b], fun j => ?_, ?_⟩
    · rw [dLine, smul_sub]
      fin_cases j
      · exact ha
      · exact hb
    · rw [Pi.one_apply, one_mul, Fin.sum_univ_two]
      intro y
      change (E.dLine D A).size w (x - (u D * a + v D * b)) y ≤ _
      rw [← e, sub_self, Line.size_zero]
      exact (Real.exp_pos _).le

end OAI.NumberTheory.BSD.RADCOM.LitKernel
