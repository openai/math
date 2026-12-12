module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Components
import OAI.NumberTheory.Transcendence.Groups.Group.Image

/-!
# Small–big block correspondence

Pair small GSp with the larger GSp respecting the block decomposition.
Its adjoint image relates pure points. We analyze this image for the thin
relation test, reducing to a two-by-two matrix computation.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Tri
open scoped QGrp

def block : Subgroup (S.G × S.big.G) where
  carrier := {a |
    (∀ v, run a.2.val (tri 0 v 0) = tri 0 (run a.1.val v) 0) ∧
    (∀ w, midC (run a.2.val w) = run a.1.val (midC w))}
  one_mem' := by simp [run_one]
  mul_mem' := by
    rintro a b ⟨h,k⟩ ⟨h',k'⟩
    simp [run_mul,h,k,h',k']
  inv_mem' := by
    rintro a ⟨h,k⟩
    refine ⟨fun v => run_inj a.2.val ?_,fun w => run_inj a.1.val ?_⟩
    · simp [h,run_mul_inv]
    · rw [← k]
      simp [run_mul_inv]

lemma block_closed : ZClosed (S.block : Set (S.G × S.big.G)) := by
  change ZClosed {a : S.G × S.big.G |
    (∀ v, run a.2.val (tri 0 v 0) = tri 0 (run a.1.val v) 0) ∧
    (∀ w, midC (run a.2.val w) = run a.1.val (midC w))}
  rw [ofPred_and,ofPred_forall,ofPred_forall]
  apply ZClosed.inter
  · exact zClosed_iInter fun _ => (run_regular regular_snd.subtype_val regular_const).zClosed_eq
      (tri_regular regular_const (run_regular regular_fst.subtype_val regular_const) regular_const)
  · exact zClosed_iInter fun _ => (mid_regular.comp (run_regular regular_snd.subtype_val regular_const)).zClosed_eq
      (run_regular regular_fst.subtype_val regular_const)

lemma block_gal (σ) {a b} (h : (a,b) ∈ S.block) :
    (S.G.gal σ a,S.big.G.gal σ b) ∈ S.block := by
  constructor
  · intro v
    have e (z : n → ℂ) : twist σ (tri 0 z 0) = tri 0 (twist σ z) 0 := by
      rw [twist_tri,map_zero]
    change run (twist σ b.val) (tri 0 v 0) = tri 0 (run (twist σ a.val) v) 0
    have h₁ (z) : run b.val (tri 0 z 0) = tri 0 (run a.val z) 0 := h.1 z
    rw [← twist_twist_symm σ v, ← e, ← twist_run,h₁,e,twist_run]
  · intro w
    have e (v : Three n → ℂ) : midC (twist σ v) = twist σ (midC v) := rfl
    change midC (run (twist σ b.val) w) = run (twist σ a.val) _
    have h₂ (v) : midC (run b.val v) = run a.val (midC v) := h.2 v
    rw [← twist_twist_symm σ w, ← twist_run, e,e,h₂,twist_run]

omit [Fintype n] [DecidableEq n] in
lemma eig_mid (v : n → ℂ) : eig 0 v 0 = tri 0 v 0 := by simp [eig]

lemma block_h (s) : (S.hG s, S.big.hG s) ∈ S.block := by
  constructor
  · intro v
    rw [← eig_mid,S.run_big,mul_zero,mul_zero,eig_mid]
  · intro w
    induction w using casesEig
    rw [S.run_big]
    rfl

lemma block_scal (t) : (S.scal t, S.big.scal t) ∈ S.block := S.block_h _

lemma block_L (g) : (g, S.emb (S.L g)) ∈ S.block := by
  constructor
  · intro v
    rw [S.emb_val,S.run_L,mul_zero]
  · intro w
    induction w using casesTri
    rw [S.emb_val,S.run_L]
    rfl

lemma block_u (z) : (1, S.emb (S.u z)) ∈ S.block := by
  constructor
  · intro v
    rw [S.emb_val,S.run_u,mul_zero,add_zero]
    simp [run_one]
  · intro w
    induction w using casesTri
    rw [S.emb_val,S.run_u]
    simp [run_one]

lemma block_matrix {g} (h : (1,g) ∈ S.block) : ∃ a b c d, ∀ x v y,
    run g.val (eig x v y) = eig (x*a+y*b) v (x*c+y*d) := by
  have column (x y) : ∃ a c, run g.val (eig x 0 y) = eig a 0 c := by
    have hm : midC (run g.val (eig x 0 y)) = 0 :=
      (h.2 _).trans (run_one _)
    simpa [hm] using -- witness
      (show ∃ a c, run g.val (eig x 0 y) =
        eig a (midC (run g.val (eig x 0 y))) c from ⟨_,_,(eig_eta _).symm⟩)
  obtain ⟨a,c,h₁⟩ := column 1 0
  obtain ⟨b,d,h₂⟩ := column 0 1
  refine ⟨a,b,c,d,fun x v y => ?_⟩
  have hm : run g.val (eig 0 v 0) = eig 0 v 0 := by
    rw [eig_mid]
    exact (h.1 _).trans (by simp [run_one])
  rw [show eig x v y = x • eig 1 0 0 + y • eig 0 0 1 + eig 0 v 0 by simp,
      map_add,map_add,map_smul,map_smul,h₁,h₂,hm,eig_smul,eig_smul,eig_add,eig_add]
  simp

def two : ℂˣ := Units.mk0 (2:ℂ) (by norm_num)

lemma block_candidate {g} (h : (1,g) ∈ S.block)
    (hc : S.big.hG (two,1) * g * (S.big.hG (two,1))⁻¹ = g ^ 2) :
    ∃ b, ∀ x v y, run g.val (eig x v y) = eig (x+y*b) v y := by
  obtain ⟨a,b,c,d,hm⟩ := S.block_matrix h
  rw [mul_inv_eq_iff_eq_mul,sq] at hc
  have col (x y) := congrArg (fun u => run u.val (eig x 0 y)) hc
  simp only [Subgroup.coe_mul,run_mul,hm,S.run_big,map_zero,eig_eq] at col
  have h₁ := col 1 0
  have h₂ := col 0 1
  simp [two] at h₁ h₂

  have hbc : b*c = 0 := by linear_combination (2*c*h₂.1 - b*h₁.2)/3
  have ha : a*(a-1) = 0 := by linear_combination -h₁.1/2 - hbc
  have hd : d*(d-1) = 0 := by linear_combination -h₂.2 - hbc
  rw [mul_eq_zero,sub_eq_zero] at ha hd
  have hsum : 1 - 2*(a+d) ≠ 0 := by
    rcases ha with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num
  have cz : c = 0 := (mul_eq_zero.mp
    (show (1-2*(a+d))*c = 0 by linear_combination h₁.2)).resolve_left hsum
  subst c
  have inj {x y} (hz : x*a+y*b = 0) (hy : y*d = 0) :
      x = 0 ∧ (0 : n → ℂ) = 0 ∧ y = 0 := by
    rw [← eig_eq_zero]
    apply run_inj g.val
    rw [hm,map_zero,eig_eq_zero,mul_zero,zero_add]
    exact ⟨hz,rfl,hy⟩

  have ha : a = 1 := ha.resolve_left fun e =>
    one_ne_zero (inj (x := 1) (y := 0) (by simp [e]) (zero_mul _)).1
  have hd : d = 1 := hd.resolve_left fun e =>
    one_ne_zero (inj (x := -b) (y := 1) (by simp [ha]) (by simp [e])).2.2
  exact ⟨b, by simpa [ha,hd] using hm⟩

variable [Needs]

/-- Adjoint image. -/
def bridge : Subgroup (S.pure.P × S.big.pure.P) :=
  S.block.map (S.q.hom.prodMap S.big.q.hom)

lemma bridge_mem {a b} (h : (a,b) ∈ S.block) :
    (S.q a,S.big.q b) ∈ S.bridge := ⟨_,h,rfl⟩

lemma bridge_closed : ZClosed (S.bridge : Set (S.pure.P × S.big.pure.P)) :=
  S.block_closed.map ((S.q.regular.comp regular_fst).prodMk (S.big.q.regular.comp regular_snd))

lemma bridge_gal (σ a b) (h : (a,b) ∈ S.bridge) :
    (S.pure.P.gal σ a, S.big.pure.P.gal σ b) ∈ S.bridge := by
  obtain ⟨⟨x,y⟩,h,e⟩ := h
  change (S.q x,S.big.q y) = _ at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [← S.q.gal, ← S.big.q.gal]
  exact S.bridge_mem (S.block_gal σ h)

lemma kernel {b} (h : (1,b) ∈ S.bridge) :
    ∃ g, (1,g) ∈ S.block ∧ S.big.q g = b := by
  obtain ⟨⟨a,g⟩,h,e⟩ := h
  change (S.q a,S.big.q g) = _ at e
  obtain ⟨ha,rfl⟩ := Prod.mk.inj e
  obtain ⟨t,rfl⟩ := (S.q_one _).mp ha
  have hg := S.block.mul_mem (S.block.inv_mem (S.block_scal t)) h
  change ((S.scal t)⁻¹ * S.scal t, (S.big.scal t)⁻¹ * g) ∈ S.block at hg
  rw [inv_mul_cancel] at hg
  exact ⟨_,hg,by rw [map_mul,map_inv,S.big.q_scal S.big.adj, inv_one, one_mul]⟩

lemma kernel_inj {g g'} (h : (1,g) ∈ S.block) (h' : (1,g') ∈ S.block)
    (he : S.big.q g = S.big.q g') : g = g' := by
  obtain ⟨t,rfl⟩ := S.big.q_eq he
  have := S.nonempty
  obtain ⟨v,hv⟩ := exists_ne (0 : n → ℂ)
  have eq := h.1 v
  change run (S.big.scal t * g').val _ = _ at eq
  have e' : run g'.val (tri 0 v 0) = tri 0 v 0 := (h'.1 v).trans (by simp [run_one])
  rw [Subgroup.coe_mul,run_mul,e',S.big.run_scal,tri_smul] at eq
  have vt : (t:ℂ) • v = v := (show (t:ℂ) • v = run 1 v from congrArg midC eq).trans (run_one v)
  have ht : t = 1 := Units.ext (smul_left_injective ℂ hv (vt.trans (one_smul ..).symm))
  rw [ht,map_one,one_mul]

lemma candidate_form {b}
    (h : Candidate S.bridge (S.big.hG.map S.big.q) b) :
    ∃ g z, S.big.q g = b ∧ z ≠ 0 ∧
      ∀ x v y, run g.val (eig x v y) = eig (x+y*z) v y := by
  obtain ⟨hb,hn,hc⟩ := h
  obtain ⟨g,hg,rfl⟩ := S.kernel hb
  let l := S.big.hG (two,1)
  have ha := S.block_h (two,1)
  have hin : (1,l*g*l⁻¹) ∈ S.block := by
    simpa using S.block.mul_mem (S.block.mul_mem ha hg) (S.block.inv_mem ha)
  have sq : (1,g^2) ∈ S.block := by
    rw [pow_two]
    simpa using S.block.mul_mem hg hg
  have e := S.kernel_inj hin sq (by rw [map_mul,map_mul,map_inv,map_pow]; exact hc)
  obtain ⟨z,hz⟩ := S.block_candidate hg e
  refine ⟨_,_,rfl,?_,hz⟩
  rintro rfl
  have : g = 1 := by
    refine run_ext_sub fun w => ?_
    induction w using casesEig
    simp [hz,run_one]
  exact hn (by rw [this,map_one])

lemma to_base {a b} (h : (a,b) ∈ S.bridge)
    {y : Hodge S.big.pure.P} (hy : ∀ s, y s = b * S.big.q (S.big.hG s) * b⁻¹)
    {t} (ht : Candidate S.bridge y t) :
    Candidate S.bridge (S.big.hG.map S.big.q) (b⁻¹*t*b) := by
  obtain ⟨ht,hn,hc⟩ := ht
  rw [hy] at hc
  refine ⟨?_, ?_, ?_⟩
  · simpa using S.bridge.mul_mem (S.bridge.mul_mem (S.bridge.inv_mem h) ht) h
  · simpa [mul_assoc,inv_mul_eq_one,eq_comm] using hn
  · let l := S.big.q (S.big.hG (two,1))
    change b * l * b⁻¹ * t * (b*l*b⁻¹)⁻¹ = t ^ 2 at hc
    change l * _ * l⁻¹ = _
    calc
      _ = b⁻¹ * (b * l * b⁻¹ * t * (b*l*b⁻¹)⁻¹) * b := by group
      _ = _ := by rw [hc,pow_two,pow_two]; group

lemma thin {a b} (h : (a,b) ∈ S.bridge)
    {x : Hodge S.pure.P} {y : Hodge S.big.pure.P}
    (hx : ∀ s, x s = a * S.q (S.hG s) * a⁻¹)
    (hy : ∀ s, y s = b * S.big.q (S.big.hG s) * b⁻¹) :
    Thin x y 1 := by
  refine ⟨_,S.bridge_closed,S.bridge_gal,?_,fun t ht => ⟨rfl,fun t' ht' => ?_⟩⟩
  · intro s
    rw [hx,hy]
    exact S.bridge.mul_mem (S.bridge.mul_mem h (S.bridge_mem (S.block_h s))) (S.bridge.inv_mem h)
  obtain ⟨g,z,hg,hz,e⟩ := S.candidate_form (S.to_base h hy ht)
  obtain ⟨g',z',hg',hz',e'⟩ := S.candidate_form (S.to_base h hy ht')
  let u := Units.mk0 (z'/z) (div_ne_zero hz' hz)
  have hu : (u:ℂ)*z = z' := div_mul_cancel₀ _ hz
  have e : S.big.hG (u,1) * g = g' * S.big.hG (u,1) := by
    refine run_ext_sub fun w => ?_
    induction w using casesEig
    rw [Subgroup.coe_mul,Subgroup.coe_mul,run_mul,run_mul,e,
      S.run_big,S.run_big,e',Units.val_one,one_mul,mul_add,mul_left_comm _ _ z,hu]

  refine ⟨u, ?_⟩
  rw [hy,mul_inv_eq_iff_eq_mul]
  have eq := congrArg S.big.q.hom e
  rw [map_mul,map_mul,hg,hg'] at eq
  simpa [mul_assoc] using congrArg (fun x => b*x*b⁻¹) eq

lemma bridge_L (g) : (S.q g,S.i (S.L g)) ∈ S.bridge := S.bridge_mem (S.block_L g)

lemma bridge_u (z) : (1,S.i (S.u z)) ∈ S.bridge := by
  rw [← map_one S.q.hom]
  exact S.bridge_mem (S.block_u z)

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
