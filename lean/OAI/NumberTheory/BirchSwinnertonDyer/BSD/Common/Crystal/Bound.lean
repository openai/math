module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Simple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Simple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.WittLift.WittLift
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# The Dieudonné length bound for finite groups

By simple filtration and residue field extension,
length D(G) ≤ v_p |G|.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.Crystal

variable {p : Nat.Primes} {A B X : Test p}
variable {k : Type} [Field k]

namespace Frame

lemma bijective (F F' : Frame p k) (j : F.test.Hom F'.test) (h : j.s = RingHom.id k) :
    Function.Bijective j.r := by
  obtain ⟨l,hl,h1⟩ := F.section_exists j
  have e x : l (j.r x) = x := by rw [← mul_one (j.r x),hl,h1,mul_one]
  refine ⟨Function.LeftInverse.injective e, fun y => ⟨l y,?_⟩⟩
  apply ext_complete p
  intro n
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    obtain ⟨x,hx⟩ := F.surj (F'.red y)
    obtain ⟨z,hz⟩ := (F'.ker (y-j.r x)).mp (show F'.test.red _ = 0 by
      rw [map_sub,j.comm,h,RingHom.id_apply]; exact sub_eq_zero.mpr hx.symm)
    rw [sub_eq_iff_eq_add.mp hz,map_add,e,map_add,add_sub_add_right_eq_sub,
      ← nsmul_eq_mul,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,← mul_sub,pow_succ']
    exact mul_dvd_mul_left _ (ih z)

variable [CharP k p.val] [PerfectRing k p.val]

private abbrev witt (p : Nat.Primes) (k : Type) [Field k] [CharP k p.val] [PerfectRing k p.val] :
    Frame p k where
  W := WittVector p.val k
  regular := ⟨IsRegular.of_ne_zero (WittVector.p_nonzero p k)⟩
  red := WittVector.constantCoeff
  surj := WittVector.constantCoeff_surjective p.val
  ker x := by rw [← RingHom.mem_ker,WittVector.ker_constantCoeff,Ideal.mem_span_singleton]

lemma initial (A : Test p) [IsAdicComplete A.J A.R] (f : k →+* A.S) :
    ∃ (F : Frame p k) (i : F.test.Hom A), i.s = f ∧
      ∀ j : F.test.Hom A, j.s = f → j = i := by
  obtain ⟨g,hg,ug⟩ := Hodge.WittLift.existsUnique (p:=p.val) _ A.surj f
  refine ⟨witt p k, ⟨g,f,DFunLike.congr_fun hg⟩, rfl,
    fun j hj => Test.Hom.ext (ug _ (RingHom.ext ?_))⟩
  exact fun x => (j.comm x).trans (congrFun (congrArg DFunLike.coe hj) _)

lemma extend_ac (F : Frame p k) :
    ∃ F' : Frame p (AlgebraicClosure k), Nonempty (F.test.Hom F'.test) := by
  have : IsAdicComplete (RingHom.ker F.red) F.W := by rw [F.ker_ideal]; infer_instance
  obtain ⟨g,hg⟩ := Hodge.WittLift.existence (p := p.val) F.red F.surj (RingHom.id k)
  let j : (witt p k).test.Hom F.test := ⟨g,.id _,DFunLike.congr_fun hg⟩
  let f := algebraMap k (AlgebraicClosure k)
  have := (f.charP_iff f.injective p.val).mp inferInstance
  let e := RingEquiv.ofBijective _ (bijective _ _ j rfl)
  refine ⟨witt p _,(WittVector.map f).comp e.symm.toRingHom, f, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  change ((WittVector.map f) (e.symm (e x))).coeff 0 = f (F.red (g x))
  rw [e.symm_apply_apply,WittVector.map_coeff]
  exact congrArg f (DFunLike.congr_fun hg x).symm

end Frame

lemma Test.Cover.trans {i : A.Hom B} {j : B.Hom X} (h : Cover i) (h' : Cover j) :
    Cover (i.trans j) := by
  obtain ⟨a,ha,ea⟩ := h.split
  obtain ⟨b,hb,eb⟩ := h'.split
  refine ⟨RingHom.Flat.comp (show i.r.Flat from h.flat) (show j.r.Flat from h'.flat),
    a.comp b,fun r x => ?_,by simp [eb,ea]⟩
  change a (b (j.r (i.r r) * x)) = _
  rw [hb,ha]; rfl

lemma Surj.of_bc {G H : GS A.S} {f : G ⟶ H} {j : A.Hom B}
    (hj : Test.Cover j) (h : Surj (f.bc j.s)) : Surj f := by
  intro X a y
  let q := Test.square a j hj.flat
  have hl : Test.Cover q.left := by
    obtain ⟨l,hl,h1⟩ := hj.split
    exact ⟨q.flat,_, q.π_linear hl, by simpa [h1] using q.π_left hl 1⟩
  obtain ⟨Y,i,hi,x,hx⟩ := h q.right (pt H q.left q.comm y)
  have e : a.trans (q.left.trans i) = (j.trans q.right).trans i :=
    congrArg (·.trans i) q.comm
  refine ⟨Y,q.left.trans i,hl.trans hi,?_⟩
  suffices ∀ b (he : _=b), ∃ x, ap f b x = pt H (q.left.trans i) he y from this _ rfl
  intro b he
  rw [he] at e
  subst_vars
  exact ⟨x,hx.trans (pt_pt q.left i q.comm rfl y)⟩

variable [CharP k p.val] (F : Frame p k)
variable {G H : GS k}

open scoped TensorProduct

private lemma surj_ac [IsAlgClosed k] [G.FiniteFree] [H.FiniteFree]
    (f : G ⟶ H) (hf : GS.FpqcEpi f) (n : ℕ) (hk : p.val^n • 𝟙 G = 0) :
    Surj (A:=F.test) f := by
  intro X a y
  obtain ⟨T,_,_,_,_,_,x,hx⟩ := GS.liftsFree_p_kernel p n f hf
    (GS.killed_of_mono (GS.kerι f) hk) X.R X.surj a.s y.val
  obtain ⟨Y,i,hi,g,hg⟩ := X.cover_extend (S:=T) (FaithfulSMul.algebraMap_injective ..)
  have e : g.comp (algebraMap X.S (X.S ⊗[X.R] T)) = i.s := RingHom.ext hg
  refine ⟨Y,i,hi,⟨G.map g (congrArg (·.comp a.s) e) x, n, ?_⟩,Subtype.ext ?_⟩
  · exact congr($(hk).app _ _)
  · change f.app _ (G.map _ _ _) = H.map _ _ _
    rw [f.naturality,hx,H.map_map]
    exact H.map_congr e y.val

theorem surj_finite [PerfectRing k p.val] [G.FiniteFree] [H.FiniteFree]
    (f : G ⟶ H) (hf : GS.FpqcEpi f) (n : ℕ) (hk : p.val^n • 𝟙 G = 0) :
    Surj (A:=F.test) f := by
  obtain ⟨F',⟨j⟩⟩ := F.extend_ac
  apply Surj.of_bc (F.cover j)
  have := (j.s.charP_iff j.s.injective p.val).mp (inferInstanceAs (CharP k _))
  intro _ a
  exact surj_ac F' (f.bc j.s) (fun {_} _ {a} => hf (f := a.comp j.s)) n (GS.killed_bc hk _) a

private lemma length_ac [IsAlgClosed k] [G.FiniteFree] (n : ℕ) (hk : p.val^n • 𝟙 G = 0) :
    Module.length F.W (D F.test G) ≤ G.finOrder.factorization p := by
  refine GS.simple_induction p n
    (fun G => Module.length F.W (D F.test G) ≤ G.finOrder.factorization p)
    ?_ ?_ _ hk
  · intro G h
    have : Subsingleton (D F.test G) := ⟨fun x y => by
      rw [← D.pull_id x, ← D.pull_id y, h.eq_of_src (𝟙 G) 0,D.pull_zero,D.pull_zero]⟩
    rw [Module.length_eq_zero]
    exact zero_le
  · intro G Q _ f hf s h ih
    have := s.finiteFree
    have su : Surj (A:=F.test) f := surj_ac F f hf n h
    let r := D.pull (A:=F.test) (GS.kerι f)
    have ex : Function.Exact (D.pull f) r.rangeRestrict := fun d =>
      (Subtype.ext_iff).trans (D.exact_ker su d)
    rw [Module.length_eq_add_of_exact _ _ (D.injective su)
      r.surjective_rangeRestrict ex, ← (GS.FpqcExact.ker hf).finOrder,
      Nat.factorization_mul (GS.finOrder_pos _).ne' (GS.finOrder_pos _).ne',
      Finsupp.add_apply,s.finOrder,p.2.factorization_self,Nat.cast_add,Nat.cast_one, add_comm]
    exact add_le_add ((Module.length_le_of_injective _ (Submodule.subtype_injective _)).trans ih)
      (length_simple F s)

variable [PerfectRing k p.val]

/-- Dieudonné length bound for finite commutative groups. -/
theorem length_bound (G : GS k) [G.FiniteFree] :
    Module.length F.W (D F.test G) ≤ G.finOrder.factorization p := by
  let T n := G.tors (p.val^n)
  have (n : ℕ) : (T n).FiniteFree := inferInstanceAs (GS.ker _).FiniteFree
  have dvd n : (T n).finOrder ∣ G.finOrder := GS.finOrder_dvd_of_mono (G.torsι _)
  have bd : BddAbove (Set.range (fun n => (T n).finOrder)) :=
    ⟨G.finOrder, by rintro _ ⟨n,rfl⟩; exact Nat.le_of_dvd G.finOrder_pos (dvd n)⟩
  obtain ⟨n,hn⟩ := Nat.sSup_mem (Set.range_nonempty _) bd
  have inj : Function.Injective (D.pull (A:=F.test) (G.torsι (p.val^n))) := by
    intro d e de
    ext X a y
    obtain ⟨m,h⟩ := y.property
    have hy : p.val^(n+m) • y.val=0 := by rw [pow_add,mul_smul,h,smul_zero]
    let z : Pt (T (n+m)) a := ⟨⟨y.val,hy⟩, n+m, Subtype.ext hy⟩
    let i := G.torsIncl (pow_dvd_pow p.val (Nat.le_add_right n m))
    have := GS.isIso_of_finOrder_le i (le_trans (le_csSup bd ⟨n+m,rfl⟩) hn.ge)
    have comp : inv i ≫ G.torsι (p.val^n) = G.torsι _ :=
      (IsIso.inv_comp_eq i).mpr rfl
    change (D.pull (G.torsι _) d).app a z = (D.pull (G.torsι _) e).app a z
    rw [← comp,D.pull_comp,D.pull_comp,de]
  refine (Module.length_le_of_injective _ inj).trans ?_
  obtain ⟨F',⟨j⟩⟩ := F.extend_ac
  refine (D.length_bc (T n) (F.cover j)).trans ?_
  have := (j.s.charP_iff j.s.injective p.val).mp (inferInstanceAs (CharP k _))
  refine (length_ac F' (G := (T n).bc j.s) n (GS.killed_bc (G.tors_killed _) _)).trans ?_
  rw [GS.finOrder_bc]
  exact Nat.cast_le.mpr ((Nat.factorization_le_iff_dvd
    (T n).finOrder_pos.ne' G.finOrder_pos.ne').mpr (dvd n) p)

end BSD.Common.Crystal

end OAI.NumberTheory.BirchSwinnertonDyer
