module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Signature
public import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Language
public import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Signature
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Transport
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Enlarge
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Hull
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.API
import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Map

/-!
# Saturation theorem

* Full rich page gives a monster. Pass it along the given extension,
  adding names to make a full page. Back substitution now gives strong
  seal maps, yielding a weak return, hence by Alias actual returns. Routine
  trim reduction allows arbitrary core targets of controlled weight.
* Given a seed, saturate an initial full page over it, obtaining a
  saturated diagram. Realize by a full page via hull. This extends
  seed by sealing again.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ink
open Sheet Filter
open Cardinal hiding mk

variable {W V : Coh} [W.Core] [W.Dense] [W.Trimmed] [V.Core]

section Trim

theorem trim_weight (F : Strong W V) [F.Trim]
    {k : Cardinal.{1}} (wt : V.Weight k) : W.Weight k where
  bundle := by
    obtain ⟨s,n,b,c⟩ := wt.bundle
    choose x a e using fun i : s => F.liftBundle (b _ i.2)
    refine ⟨Set.range x,mk_range_le.trans n,?_,?_⟩
    · rintro _ ⟨i,rfl⟩; exact a i
    · intro A h
      obtain ⟨B,m,f,hf,i⟩ := c _ (F.bundle h)
      obtain ⟨g,hg,rfl⟩ := F.c.arr_surjT
        (show f :ₒ F.c.ob A ⟶ F.c.ob (x ⟨B,m⟩) from by rw [e]; exact hf)
      exact ⟨_,Set.mem_range_self _,_,hg,(F.c.iso_arr_iffT _).mp i⟩
  cut A h := by
    refine le_trans ?_ (wt.cut _ (F.bundle h))
    rw [F.eta_ob]
    refine mk_le_of_injective (f := fun u => ⟨_, F.g.cut_le_fullT u.2⟩) ?_
    exact fun u v e => Subtype.ext ((F.g.cut_injT u.2 v.2).mp (congrArg Subtype.val e))

variable {D : Coh} [D.Core] [D.Dense] [D.Trimmed]

omit [W.Dense] [W.Trimmed] in
theorem of_trim (F : Strong W V) (G : Strong W D)
    (T : Strong D V) [T.Trim] (e : T.CompEq G F) :
    (F.Spect → G.Spect) ∧ (Returns G → Returns F) := by
  constructor
  · rintro h A B a b n U K K' r s
    refine SpectBound.reflect T.g ?_
      (fun i => G.g.cut_le_fullT (s.k_le i)) (fun i => G.g.cut_le_fullT (s.k'_le i)) ?_
    · rw [← G.g.ob_mulT]
      exact G.g.cut_le_fullT s.d_le
    · simpa only [Function.comp_def,e.g_ob,e.g_cut] using h a b s
  · intro h _ p
    obtain ⟨Z,c,d,t,r,m⟩ := h p
    refine ⟨Z,c,d,t,{ r with via := T.comp r.via, trim := inferInstance, out := ?_ },m⟩
    rw [Strong.compEq_iff, Strong.comp_assoc,r.out.eq,e.eq]

end Trim

variable [ComparisonTheory] [AliasTheory] {X : Type 1}

theorem returns [V.Dense] [V.Trimmed]
    {R : Page W X} (rich : R.Rich) (full : R.Full)
    (F : Strong W V) (s : F.Spect) (wt : V.Weight #X) :
    Returns F := by
  have := rich.nonempty
  obtain ⟨S,e,q⟩ := (R.push F).enlarge_full wt
  obtain ⟨b⟩ := rich.back S (by rw [e]; exact R.pass_push F s)
  let z (i) : Seal S (b.tgt i) := ((b.pass i).seal q).some
  let old := rename (X := X) (Y := X ⊕ X) Sum.inl
  refine AliasTheory.returns F
    { J := Letter X
      A := R.A
      covers := full.covers
      I := Pins X
      l := atTop
      neBot := inferInstance
      small := Pins.eventually_forall
      h := fun i => (z i).F
      spect := fun i => (z i).spect
      iso := fun i x => (z i).via.iso (old x)
      isIso := ?_
      one := .of_forall fun i => by rw [show old 1 = 1 from rename_one _]; exact (z i).via.one
      plus := fun x y => .of_forall fun i => by simp only [old, rename_plus, (z i).via.plus]
      mul := fun x y => .of_forall fun i => by simp only [old, rename_mul, (z i).via.mul]
      cut := ?_ }
  · intro x
    filter_upwards [b.bun x] with i hi
    refine ⟨?_, (z i).via.isIso _⟩
    rw [← R.push_bun F, ← e, Page.pull_bun]
    exact hi ▸ (z i).via.on (old x)
  · intro x U u
    obtain ⟨a,rfl⟩ := full.mark u
    filter_upwards [b.mark x a] with i hi
    rw [← R.push_mark F, ← e, Page.pull_mark]
    exact ((z i).via.cut (S.le ..)).trans (((z i).mark ..).trans hi)

theorem monster [TrimTheory] {R : Page W X} (rich : R.Rich) (full : R.Full) : W.Monster where
  some := by
    refine ⟨#X,rich.toSaturationCard,rich.weight full,?_⟩
    intro V _ F s wt
    obtain ⟨D,_,_,_,T,_⟩ := TrimTheory.exists_trim V
    obtain ⟨G,e⟩ := TrimTheory.factor T F
    obtain ⟨g,r⟩ := of_trim F G T e
    exact r (returns rich full G (g s) (trim_weight T wt))

end OAI.NumberTheory.BSD.RADCOM.Coh.Ink

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Ink

public theorem provideSaturation
    [ComparisonTheory] [HullTheory] [TrimTheory] [AliasTheory]
    [PageCompactness] [Positive.PositiveLemma.{1}] :
    SatTheory where
  exists_sat W _ _ _ := by
    obtain ⟨X,_,R,full⟩ := Page.seed W
    obtain ⟨Y,D,f,sat,send⟩ := Positive.PositiveLemma.exists_sat theory R.consistent threshold
    obtain ⟨U,_,S,s⟩ := sat.consistent
    obtain ⟨V,c,d,t,T,q,p⟩ := Page.realize (S.rich sat s).hull
    have h : D ⊆ T.diagram := fun _ a => p (s a)
    have r : Pass R (T.pull f) :=
      fun _ a => (T.pull_holds _ _).mpr (h (send a))
    obtain ⟨z⟩ := r.seal full
    exact ⟨V,c,d,t,monster (T.rich sat h) q,⟨z.F⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
