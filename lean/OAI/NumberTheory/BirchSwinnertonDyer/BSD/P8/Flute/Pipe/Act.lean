module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Drum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Podium

/-!
# From eigenfunction to action

Surjectivity of sing (by the matching bounds), then
build the abelian variety with action via Scale. The
points `stone` and `drum` pull back the chosen differential
to scalar multiples of the eigenfunction, so by
universality this yields actual endomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe

open BSDSpec.P8.Flute Common Modular GF Chimes CategoryTheory Module
open scoped TensorProduct


open UpperHalfPlane CongruenceSubgroup Hecke
open scoped MatrixGroups ModularForm

variable {N : ℕ}

structure Notes (a : ℕ → ℂ) (η : DirichletCharacter ℂ N) : Prop where
  zero : a 0 = 0
  one : a 1 = 1
  recurs (p : Nat.Primes) (n : ℕ) :
    a p * a n = a (p * n) +
      if p.val ∣ n then p.val * η p.val * a (n / p) else 0


lemma riff {P : ℕ → Prop} (z : P 0) (u : P 1)
    (k : ∀ (p : Nat.Primes) (n : ℕ), P n → P (n/p) → P (p*n)) :
    ∀ n, P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · rwa [h]
    by_cases t : n = 1
    · rwa [t]
    obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd t
    have lt : m < p*m :=
      lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul h)) hp.one_lt
    exact k ⟨p,hp⟩ m (ih m lt) (ih _ (lt_of_le_of_lt (Nat.div_le_self ..) lt))

variable {a : ℕ → ℂ} {η : DirichletCharacter ℂ N}

private lemma notes_subfield (h : Notes a η) (K : IntermediateField ℚ ℂ)
    (hp : ∀ p : Nat.Primes, a p ∈ K)
    (he : ∀ d, η d ∈ K) : E a ≤ K := by
  have : ∀ n, a n ∈ K := by
    refine riff (h.zero.symm ▸ K.zero_mem) (h.one.symm ▸ K.one_mem) ?_
    intro p n hn hn'
    rw [eq_sub_of_add_eq (h.recurs p n).symm]
    refine K.sub_mem (K.mul_mem (hp p) hn) ?_
    split
    · exact K.mul_mem (K.mul_mem (K.natCast_mem _) (he _)) hn'
    exact K.zero_mem
  exact IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr this)


variable [NeZero N]

lemma Notes.mem (h : Notes a η) : etaMem a η := by
  have ha (n) : a n ∈ E a := (toE a n).property
  have hp (p : Nat.Primes) : η p.val ∈ E a := by
    have e := h.recurs p p
    rw [_root_.ite_eq_left dvd_rfl, Nat.div_self p.prop.pos, h.one, mul_one] at e
    have eq : η p.val = (a p * a p - a (p*p)) / p.val := by
      rw [eq_div_iff (by exact_mod_cast p.prop.ne_zero),e]
      ring
    rw [eq]
    exact (E a).div_mem ((E a).sub_mem ((E a).mul_mem (ha _) (ha _)) (ha _)) ((E a).natCast_mem _)
  have : ∀ n : ℕ, η n ∈ E a := by
    apply riff
    · rw [Nat.cast_zero]
      have hz : η 0 = η 0 * η 0 := by rw [←map_mul,zero_mul]
      have : η 0 * (1-η 0) = 0 := by rw [mul_sub,mul_one,←hz,sub_self]
      rcases mul_eq_zero.mp this with e | e
      · rw [e]; exact (E a).zero_mem
      rw [←sub_eq_zero.mp e]
      exact (E a).one_mem
    · simp
    · intro p n hn _
      rw [Nat.cast_mul,map_mul]
      exact (E a).mul_mem (hp p) hn
  intro d
  simpa using this d.val


lemma onto_of_bound {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {f : V →ₗ[ℂ] W} (hi : Function.Injective f)
    (hb : finrank ℂ W ≤ finrank ℂ V) :
    finrank ℂ V = finrank ℂ W ∧ Function.Surjective f := by
  have := Module.Finite.of_injective _ hi
  have e := le_antisymm (f.finrank_le_finrank_of_injective hi) hb
  exact ⟨e,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp hi⟩

attribute [local instance] Sch.integral_curve in
private lemma model (f : Cusp N) :
    ∃ (A : AV ℚ) (x : A.pt (via (F.levelField N))) (w : Forms A),
      Bright x ∧ Ready N (widen x) ∧ Universal N (widen x) ∧ tune (widen x) w = f := by
  obtain ⟨A,x,hx,r,u,Y,hY,⟨v⟩,hd⟩ := podium N
  obtain ⟨_,hb⟩ := gap v
  rw [←hd,←forms_dim] at hb
  obtain ⟨w,rfl⟩ := (onto_of_bound (sing_injective r hx) hb).2 f
  exact ⟨A,x,w,hx,r,u,(sing_coe ..).symm⟩

variable {A B : AV ℚ}

omit [NeZero N] in
private lemma ready_app (q : A.Hom B) {x : A.pt (via F)} (hx : Ready N x) :
    Ready N (q.app _ x) := by
  constructor
  · intros
    rw [turn, remap, ← q.naturality]
    congr 1
    exact hx.slash _ ‹_›
  · intro σ
    rw [shine,remap,← q.naturality]
    congr 1
    exact hx.gal _


private lemma pointed (f : Cusp N) :
    ∃ (B : AV ℚ) (x : B.pt (via (F.levelField N))) (w : Forms B),
      Bright x ∧ Ready N (widen x) ∧ Sharp w ∧ tune (widen x) w = f ∧
      ∀ (y : B.pt (via F)) (c : ℂ), Ready N y →
        tune y w = c • (f : ℍ → ℂ) →
        ∃ t : End B.toGS,
          Same y ((t : B.Hom B).app _ (widen x)) ∧ Plays w (1 ⊗ₜ[ℤ] t) c := by
  obtain ⟨A,x,v,hx,r,u,e⟩ := model f
  obtain ⟨B,q,w,hw,hq⟩ := exists_sharp v
  refine ⟨B, q.app _ x,w,hq.wide.bright hx,?_⟩
  have h : widen (q.app _ x) = q.app _ (widen x) := (q.naturality ..).symm
  rw [h,tune_app,hq.pulls]
  refine ⟨ready_app q r,hw,e,?_⟩
  intro y c hy he
  obtain ⟨t,ht⟩ := u y hy
  rw [tune_same ht,tune_app,←e,← map_smul] at he
  obtain ⟨g,rfl,hg⟩ := hq.through hw t c (tune_injective hx he)
  exact ⟨g,ht,plays_end w g c hg⟩


private lemma eigentune (h : Notes a η) {x : B.pt (via F)} (hx : Ready N x)
    {w : Forms B} (s : QSeries 1 (tune x w) a)
    (dias : ∀ γ ∈ Gamma0 N,
      tune x w ∣[(2:ℤ)] γ = η (γ 1 1) • tune x w) :
    (∀ d, tune (stone d x) w = η d • tune x w) ∧
    (∀ p, tune (drum N p x) w = a p • tune x w) := by
  have d (r) : tune (stone r x) w = η r • tune x w := by
    by_cases hu : IsUnit r
    · obtain ⟨γ,hγ,e,-⟩ := stone_diag hu.unit
      change _ = r at e
      rw [stone_turn hx hγ e,tune_int,dias γ hγ,e]
    · rw [stone_zero hu,map_zero,LinearMap.zero_apply,η.map_nonunit hu,zero_smul]
  refine ⟨d, fun p => ?_⟩
  rw [tune_drum,d]
  have hs := (s.heckeU p).add ((s.smul (η p.val)).heckeV p)
  refine ((s.smul (a p)).ext ?_).symm
  convert hs using 1
  ext n
  simp [h.recurs, mul_assoc]


structure Show (a : ℕ → ℂ) (η : DirichletCharacter ℂ N) where
  notes : Notes a η
  finite : FiniteDimensional ℚ (E a)
  B : AV ℚ
  x : B.pt (via (F.levelField N))
  bright : Bright x
  ready : Ready N (widen x)
  lower : finrank ℚ (E a) ≤ B.dim
  T : Nat.Primes → End B.toGS
  D : ZMod N → End B.toGS
  ρ : E a →ₐ[ℚ] RatEnd B
  pointT (p) : Same (drum N p (widen x)) ((T p : B.Hom B).app _ (widen x))
  pointD (d) : Same (stone d (widen x)) ((D d : B.Hom B).app _ (widen x))
  scalarT (p : Nat.Primes) : ρ (toE a p) = 1 ⊗ₜ[ℤ] T p
  scalarD (d) : ρ (toEta notes.mem d) = 1 ⊗ₜ[ℤ] D d

theorem act (h : Eigen a η) : Nonempty (Show a η) := by
  obtain ⟨f,s,dias,one,recurs⟩ := h
  have s' : Series f a := s
  have notes : Notes a η :=
    ⟨by rw [←note_eq s' 0,note_zero], one, fun p => recurs p p.prop⟩
  obtain ⟨B,x,w,hx,r,hw,e,u⟩ := pointed f
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [map_zero] at e
    have : f = 0 := DFunLike.coe_injective e.symm
    rw [←note_eq s' 1,this,map_zero] at one
    exact zero_ne_one one
  rw [←e] at dias s' u
  obtain ⟨d,t⟩ := eigentune notes r s' dias
  choose T pointT playsT using fun p => u _ _ (drum_ready r p) (t p)
  choose D pointD playsD using fun j => u _ _ (stone_ready r j) (d j)
  obtain ⟨finite,lower,ρ,hρ⟩ := scale hw hw0 (E a) fun K hK =>
    notes_subfield notes K (fun p => hK _ _ (playsT p)) (fun j => hK _ _ (playsD j))
  exact ⟨notes,finite,B,x,hx,r,lower,T,D,ρ,pointT,pointD,
    fun p => (hρ (toE a p)).unique (playsT p) hw,
    fun j => (hρ (toEta notes.mem j)).unique (playsD j) hw⟩


private lemma same_wheels {x y : B.pt (via F)} (h : Same x y)
    (g : Auto.GQ) (z : B.pt (via F)) : Same (z + turn g x) (z + turn g y) := by
  obtain ⟨c,rfl⟩ := h
  refine ⟨c,?_⟩
  rw [turn,map_add,←add_assoc]
  rw [show (F.slash g).toRingHom = (F.slash g).toAlgHom.toRingHom from rfl, remap_konst]

lemma Show.bells (s : Show a η) : Bells s.B s.x s.T (fun p => s.D p.val) := by
  refine ⟨fills s.bright, ?_, ?_⟩
  · exact fun σ => ⟨0, by rw [map_zero,add_zero]; exact s.ready.gal σ⟩
  · intro p hp
    obtain ⟨c,e⟩ := s.pointT p
    have h := same_wheels (s.pointD p.val) (vMat p) (wheels p (widen s.x))
    obtain ⟨b,k⟩ := h
    rw [drum,k,wheels_low s.ready p hp] at e
    refine ⟨b - c, ?_⟩
    rw [map_sub,←add_sub_assoc]
    exact eq_sub_of_add_eq e.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe
