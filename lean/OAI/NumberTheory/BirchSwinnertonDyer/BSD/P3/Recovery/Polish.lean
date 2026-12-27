module
-- Effacement in the low-degree Laurent comparison.

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Defect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Eventual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Recovery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.API
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Raw Stable Common _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat FM

section Four

variable {C : Type*} [Category* C] [Abelian C]
  {X Y Z W X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z}
  {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

/-- Four-lemma when one square is effaced. -/
lemma wipe {k : Z ⟶ W} (h : ExactPair f g) (hk : ExactPair g k)
    (h' : ExactPair f' g')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c)
    (ha : Epi a) (hb : Mono b) (hz : k = 0) : Mono c :=
  hk.four_mono' (k' := 0) h' h.zero a b c (𝟙 _) hf hg
    (by rw [comp_zero,hz,zero_comp]) ha hb (by infer_instance)

end Four

variable {S T : Finset Nat.Primes} {C : P4.Context}

abbrev LMap (D : Sheet C) (J : Finset ℝ) {M N : FRep (GalS ℚ S)} (f : M ⟶ N)
    (v : Place ℚ) (i : ℤ) :=
  homologyMap (((rational S).laurentFunctor D J v).map f) i

section Efface

lemma efface_local (M : FRep (GalS ℚ S)) (v : Place ℚ)
    (i : ℤ) (hi : 0 < i) :
    ∃ (T : Finset Nat.Primes) (s : S ⊆ T) (N Y : FRep (GalS ℚ T))
      (f : inflateRep s M ⟶ N) (g : N ⟶ Y),
      FRep.SES f g ∧ (f.hom.loc (rational T).ref v).H i = 0 ∧
      ∀ n, KilledBy n M.obj → KilledBy n N.obj ∧ KilledBy n Y.obj := by
  let r := (rational S).ref
  let X := M.obj.loc r v
  have := CRep.finite_H_place v X i
  obtain ⟨H,hH⟩ := (X.eventually_H_tableUnit_comp_eq_zero hi _ (r.loc_injective v)).exists
  obtain ⟨T,⟨χ,e⟩,s⟩ := ((GalS.eventually_factor_hom H.quotient).and
    (Filter.eventually_ge_atTop S)).exists
  let A := inflateRep s M
  refine ⟨T,s,FRep.of (A.obj.table χ), FRep.of (A.obj.tableQ χ),
    ⟨A.obj.tableUnit χ⟩,⟨A.obj.tableπ χ⟩,FRep.ses_iff_strict.mpr (A.obj.tableSES χ), ?_,
    fun n k => ⟨A.obj.killedBy_table χ k, A.obj.killedBy_tableQ χ k⟩⟩
  rw [← e] at hH
  exact hH

end Efface

variable {D : Sheet C} {J : Finset ℝ} {M N Y : FRep (GalS ℚ S)}

local notation "α" => Atlas.laurentAlpha (rational S) D J

lemma inflate_mono (s : S ⊆ T) (M : FRep (GalS ℚ S)) (v : Place ℚ) (i : ℤ) :
    Mono ((rational T).laurentAlpha D J (inflateRep s M) v i) ↔ Mono (α M v i) := by
  rw [Atlas.mono_laurentAlpha_iff, Atlas.mono_laurentAlpha_iff]
  let P (X : Station (.laur v)) := Mono (homologyMap (X.eval D J) i)
  exact Iff.of_eq (congrArg P (rational.enlarge_L s M v))

lemma inflate_epi (s : S ⊆ T) (M : FRep (GalS ℚ S)) (v : Place ℚ) (i : ℤ) :
    Epi ((rational T).laurentAlpha D J (inflateRep s M) v i) ↔ Epi (α M v i) := by
  rw [Atlas.epi_laurentAlpha_iff, Atlas.epi_laurentAlpha_iff]
  let P (X : Station (.laur v)) := Epi (homologyMap (X.eval D J) i)
  exact Iff.of_eq (congrArg P (rational.enlarge_L s M v))

lemma mono_laurent_step {f : M ⟶ N} {g : N ⟶ Y} (v : Place ℚ)
    {i j} (e : i+1 = j) (ses : FRep.SES f g)
    (z : (f.hom.loc (rational S).ref v).H j = 0)
    (en : Epi (α N v i)) (my : Mono (α Y v i)) : Mono (α M v j) := by
  subst j
  let ses' := ses.strict.loc (rational S).ref v
  exact wipe ((ses'.exact₃ i).map D.PW) ((ses'.exact₁ i).map D.PW)
    (((rational S).laurent_isSES D J v ses).exact₃ i)
    _ _ _ ((rational S).laurentAlpha_naturality D J v g i)
    ((rational S).laurentAlpha_δ D J v ses i)
    en my (by rw [z,D.PW.map_zero])

lemma mono_laurent (v : Place ℚ)
    (h : ∀ T N, IsIso ((rational T).laurentAlpha D J N v 0)) :
    Mono (α M v 1) :=
  let ⟨_,s,_,_,_,_,e,z,_⟩ := efface_local M v 1 (by decide)
  (inflate_mono s M v 1).mp (mono_laurent_step (i := 0) v rfl e z
    (by infer_instance) (by infer_instance))

lemma laurent_exts {f : M ⟶ N} {g : N ⟶ Y} (v : Place ℚ)
    {i j} (e : i+1 = j) (ses : FRep.SES f g)
    (h : Epi (α M v i) ∧ Mono (α M v j))
    (k : Epi (α Y v i) ∧ Mono (α Y v j)) :
    Epi (α N v i) ∧ Mono (α N v j) := by
  subst j
  let a := ses.strict.loc (rational S).ref v
  let b := (rational S).laurent_isSES D J v ses
  exact ⟨ExactPair.four_epi ((a.exact₂ i).map D.PW) ((a.exact₃ i).map D.PW)
    (b.exact₂ _) (b.exact₃ _) _ _ _ _
    ((rational S).laurentAlpha_naturality D J v f _)
    ((rational S).laurentAlpha_naturality D J v g _)
    ((rational S).laurentAlpha_δ D J v ses _)
    h.1 k.1 h.2,
    ExactPair.four_mono ((a.exact₁ i).map D.PW) ((a.exact₂ _).map D.PW)
    (b.exact₁ _) (b.exact₂ _) _ _ _ _
    ((rational S).laurentAlpha_δ D J v ses _)
    ((rational S).laurentAlpha_naturality D J v f _)
    ((rational S).laurentAlpha_naturality D J v g _)
    k.1 h.2 k.2⟩

/-- Dependencies even via *local* maps carry over to the Laurent diagram. -/
lemma LMap_factor (D : Sheet C) (J : Finset ℝ) (f : M ⟶ N) (g : Y ⟶ N) (v : Place ℚ)
    (k : M.obj.loc (rational S).ref v ⟶ Y.obj.loc (rational S).ref v)
    (e : k ≫ g.hom.loc (rational S).ref v = f.hom.loc (rational S).ref v) (i : ℤ) :
    ∃ a, a ≫ LMap D J g v i = LMap D J f v i := by
  let r : Route ((rational S).L M v) ((rational S).L Y v) := ⟨.refl _,k⟩
  have h : r.trans ((rational S).coeffL v g) = (rational S).coeffL v f := by
    exact congrArg (fun x => (⟨.refl _,x⟩ : Route ((rational S).L M v) ((rational S).L N v))) e
  refine ⟨homologyMap (r.complexMap D J) i, ?_⟩
  simp only [LMap, ← homologyMap_comp, ← Route.trans_complexMap,h]

/-! ## Inputs -/

/-- For this sheet and active axes, compact images agree:
the image of any Laurent class equals that of a correction by a
wired local Galois class. -/
def Correct (D : Sheet C) (J : Finset ℝ) (M : FRep (GalS ℚ S)) (v : SPlace ℚ S) : Prop :=
  ∀ y, ∃ a, ap ((rational S).toCompactAt D J M v 1) y =
    ap ((rational S).toCompactAt D J M v 1) (ap ((rational S).laurentAlpha D J M v.val 1) a)

/-- Geometric lifting input, for fixed v and M if the corrections exist
(corrections allowed to vary with S). -/
structure Polish (D : Sheet C) (J : Finset ℝ) : Prop where
  polish {S : Finset Nat.Primes} (M : FRep (GalS ℚ S)) (v : SPlace ℚ S)
      (corr : ∀ T, ∀ s : S ⊆ T, Correct D J (inflateRep s M) (SPlace.inclusion s v)) :
    Epi ((rational S).laurentAlpha D J M v.val 1)

/-- Compact comparison input: just the pieces needed. -/
structure ForImage (D : Sheet C) (J : Finset ℝ) (p : Nat.Primes) : Prop where
  epi {S : Finset Nat.Primes} {M : FRep (GalS ℚ S)} (hm : PrimaryAt p M)
    (km : KilledBy p M.obj) : Epi ((rational S).alpha D J M 2)
  mono {S : Finset Nat.Primes} (hm : p ∈ S) (h : dyad ∈ S) :
    Mono ((rational S).alpha D J (mu₁ hm) 3)

variable {p : Nat.Primes}

lemma Compact.forImage (cc : Compact C p) (D : Sheet C) (hr : Ready C J) :
    ForImage D J p where
  epi hm _ :=
    have := cc.iso D hr (show (2 : ℤ) < J.card by have := hr.size; omega) _ hm (by decide)
    inferInstance
  mono hm h :=
    have := cc.iso D hr (show (3 : ℤ) < J.card by have := hr.size; omega)
      _ (primary_mu₁ hm h) (by decide)
    inferInstance

/-! ## Image equality -/

local notation "r" => Atlas.ref (rational S)
local notation "cmp" => Atlas.alpha (rational S) D J
local notation "bd" => Atlas.toCompactAt (rational S) D J

/-- Wired arithmetic image membership is detected by extensions split at v. -/
private lemma mem_wired (hm : PrimaryAt p M) (km : KilledBy p M.obj)
    (v : SPlace ℚ S)
    (x : El (D.PW.obj (M.obj.Hc r (1+1))))
    (h : ∀ (X : FRep (GalS ℚ S)) (f : mu₁ hm.mem ⟶ X) (g : X ⟶ M) (e : FRep.SES f g),
      (∃ s, s ≫ g.hom.loc r v = 𝟙 _) →
        ap (D.PW.map (e.strict.δc r (1+1))) x = 0) :
    ∃ a, ap (D.PW.map (M.obj.toCompactAt r v 1)) a = x := by
  have := ar_fin hm (1+1)
  apply (supported D.PW x).lift (M.obj.toCompactAt r v 1)
  intro t rel
  by_contra outside
  obtain ⟨X,xf,xd,_,f,g,seq,ne,s⟩ := M.obj.detected_outside r (.prime hm.mem) km v t outside
  exact ne (rel (seq.δc r (1+1)) (h (FRep.of X) ⟨f⟩ ⟨g⟩ (FRep.ses_iff_strict.mpr seq) s))

/-- A local splitting kills connecting maps on the geometric local contribution.
Indeed it lifts even on cohomology before taking boundary. -/
private lemma kill (v : SPlace ℚ S)
    (f : Y ⟶ N) (g : N ⟶ M) (e : FRep.SES f g)
    (split : ∃ s, s ≫ g.hom.loc r v = 𝟙 _) (y) :
    ap (((rational S).compact_isSES D J e).δ (1+1)) (ap (bd M v 1) y) = 0 := by
  obtain ⟨s,hs⟩ := split
  obtain ⟨a,ha⟩ := LMap_factor D J (𝟙 M) g v.val s hs 1
  have id : LMap D J (𝟙 M) v.val 1 = 𝟙 _ := by
    rw [LMap,CategoryTheory.Functor.map_id,homologyMap_id]
  rw [id] at ha
  rw [← ap_id y,← ha,ap_comp a,← ap_comp _ (bd M v 1),
    (rational S).toCompactAt_naturality,ap_comp,
    ← ap_comp,(((rational S).compact_isSES D J e).exact₃ (1+1)).zero,ap_zero]

variable (cc : ForImage D J p)

include cc in
lemma ForImage.correct (hm : PrimaryAt p M) (km : KilledBy p M.obj)
    (v : SPlace ℚ S) : Correct D J M v := by
  intro y
  have : Epi (cmp M (1+1)) := cc.epi hm km
  obtain ⟨x,hx⟩ := surjective_ap (cmp M (1+1)) (ap (bd M v 1) y)
  obtain ⟨a,ha⟩ := mem_wired hm km v x (by
    intro X f g e split
    have : Mono (cmp (mu₁ hm.mem) (1+1+1)) := cc.mono hm.mem hm.two
    apply injective_ap (cmp (mu₁ hm.mem) (1+1+1))
    rw [← ap_comp, ← (rational S).alpha_δ D J e,ap_comp,hx,kill v f g e split,map_zero])
  exact ⟨a,by
    symm; rw [← ap_comp,(rational S).laurentAlpha_toCompactAt,ap_comp,ha,hx]⟩


/-! ## Conclusion by effacement and filtration -/

namespace ForImage

variable (polish : Polish D J)
include cc polish

private lemma surjective (hm : PrimaryAt p M) (km : KilledBy p M.obj)
    (v : SPlace ℚ S) : Epi (α M v.val 1) :=
  polish.polish M v (fun _ s => cc.correct (hm.inflate s) km _)

private lemma injective (hm : PrimaryAt p M) (km : KilledBy p M.obj)
    (v : SPlace ℚ S)
    (low : ∀ T N, IsIso ((rational T).laurentAlpha D J N v.val 0)) :
    Mono (α M v.val 2) := by
  obtain ⟨T,s,N,Y,f,g,e,hf,k⟩ := efface_local M v 2 (by decide)
  have hn := primary (s hm.mem) (s hm.two) (k p km).1
  exact (inflate_mono s M v 2).mp (mono_laurent_step v (i := 1) rfl e hf
    (cc.surjective polish hn (k p km).1 (SPlace.inclusion s v))
    (mono_laurent v low))

private lemma both (hm : PrimaryAt p M)
    (v : SPlace ℚ S)
    (low : ∀ T N, IsIso ((rational T).laurentAlpha D J N v.val 0)) :
    Epi (α M v.val 1) ∧ Mono (α M v.val 2) :=
  primary_induction (fun M => Epi (α M v.val 1) ∧ Mono (α M v.val 2))
    (fun _ hn kn => ⟨cc.surjective polish hn kn v, cc.injective polish hn kn v low⟩)
    (laurent_exts v (i := 1) (j := 2) rfl) hm

theorem primary (hm : Admissible {p} M.obj)
    (v : Place ℚ)
    (low : ∀ T N, IsIso ((rational T).laurentAlpha D J N v 0)) :
    IsIso (α M v 1) ∧ Mono (α M v 2) := by
  obtain ⟨T,s,mem,two,hv⟩ : ∃ T, S ⊆ T ∧ p ∈ T ∧ dyad ∈ T ∧ v ∈ Splaces ℚ T := by
    cases v with
    | finite v =>
      exact ⟨insert v.p (insert p (insert dyad S)),by simp +contextual [Finset.subset_iff]⟩
    | infinite => exact ⟨insert p (insert dyad S),by simp +contextual [Finset.subset_iff]⟩
  obtain ⟨e,m⟩ := cc.both polish (M := inflateRep s M) ⟨mem,two,hm⟩ ⟨v,hv⟩ low
  have := (inflate_epi s M v 1).mp e
  have := mono_laurent (M := M) v low
  exact ⟨isIso_of_mono_of_epi _, (inflate_mono s M v 2).mp m⟩

end ForImage

lemma Compact.low (cc : Compact C p) (lo : Local C)
    (polish : ∀ (D : Sheet C) J, Ready C J → Polish D J)
    (D : Sheet C) (J) (M : FRep (GalS ℚ S)) (hm : PrimaryAt p M)
    (hr : Ready C J) (v : SPlace ℚ S) :
    IsIso ((rational S).laurentAlpha D J M v.val 0) ∧
      IsIso ((rational S).laurentAlpha D J M v.val 1) ∧
      Mono ((rational S).laurentAlpha D J M v.val 2) :=
  ⟨(lo.low D hr M v).1,
    (cc.forImage D hr).primary (polish D _ hr) hm.primary v
      (fun _ N => (lo.low D hr N v).1)⟩

theorem Compact.stableInput (cc : Compact C p) (lo : Local C)
    (polish : ∀ (D : Sheet C) J, Ready C J → Polish D J) :
    StableInput C p where
  compact D _ M hm i hi hr :=
    cc.iso D (ready (hr.lower hi)) (by have := hr.le; omega) M hm hi
  low D J M hm hr v := cc.low lo polish D J M hm (ready hr) v
  away {S} D J M hm v _ ne i _ hr := by
    rw [Atlas.isIso_laurentAlpha_iff, ← quasiIsoAt_iff_isIso_homologyMap]
    exact Absolute.laur D hr ne ((rational S).locDial _) M hm.primary

theorem Start.results (cc : Start C) (lo : Local C)
    (polish : ∀ (D : Sheet C) J, Ready C J → Polish D J) :
    Results C where
  toLocal := lo
  finite_u D _ h _ hm := cc.finite_u D h hm
  two := cc.two.stableInput lo polish
  low_two := cc.two.low lo polish
  dyad_T D _ h hd := cc.dyad_T D h hd
  of_bound b := (cc.of_bound b).stableInput lo polish

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
