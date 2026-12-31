module

public import OAI.NumberTheory.Langlands.CubeRotor
public import OAI.NumberTheory.Langlands.Sq.Sq
import OAI.NumberTheory.Langlands.Sq.SqBasic
import OAI.NumberTheory.Langlands.ActionA.CoherentOn
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
import OAI.NumberTheory.Langlands.Length.LengthPrecomp

/-!
# Restricting rotor Hall to the coherent part

Rotor Hall is used on a powered eye under richness alone. Coherence is
automatic on evaluated wires, not necessarily throughout the heart.
Apply rotor Hall on the full abelian subcategory of subquotients of
evaluations.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ActionA

open scoped Ac

universe u
variable {N C : Ac.{u}} [Tensor N] [Abel C]

omit [Tensor N] in
private def zone (F : AF N C) : FullSub C where
  mem X := ∃ A : N, Nonempty (Sq (F A) X)
  zero := ⟨0, ⟨.epi _ F.zeroIso.hom_epic⟩⟩
  add := by
    rintro X Y ⟨A,⟨q⟩⟩ ⟨B,⟨r⟩⟩
    exact ⟨bip A B, ⟨.span _ _
      ((bip.monic_map q.hi.incl_monic r.hi.incl_monic).seq (F.bipIso A B).inv_monic)
      (bip.epic_map q.proj_epic r.proj_epic)⟩⟩

omit [Tensor N] in
private instance (F : AF N C) : (zone F).Stable := by
  apply FullSub.stable_of_chosen
  · rintro X Y f ⟨A,⟨q⟩⟩ -
    exact ⟨A, ⟨q.seq (.mono _ f.ker.incl_monic)⟩⟩
  · rintro X Y f - ⟨B,⟨q⟩⟩
    exact ⟨B, ⟨q.seq (.epi _ f.range.proj_epic)⟩⟩

variable {S : ActionA C N} (m : (regular N).ModFun S) (he : ∀ Y, (S.right Y).Exact)

private abbrev Z := zone m.toAF

include he in
private lemma closed {X} (hx : (Z m).mem X) (Y) : (Z m).mem (S X Y) := by
  obtain ⟨A,⟨q⟩⟩ := hx
  exact ⟨A ⊗ₒ Y,⟨.span _ _ (((he Y).map_monic q.hi.incl_monic).seq (m.move A Y).hom_monic)
    ((he Y).map_epic q.proj_epic)⟩⟩

@[instance_reducible]
private def restricted : ActionA (Z m).cat N where
  obj X Y := ⟨_,closed m he X.property Y⟩
  map f g := S.map ((Z m).incl.map f) g
  map_aid X Y := S.map_aid X.val Y
  map_seq f f' g g' := S.map_seq f f' g g'
  add_map f f' g := S.add_map f f' g
  map_add f g g' := S.map_add f g g'
  assoc X a b := (Z m).liftIso (S.assoc X.val a b)
  unit X := (Z m).liftIso (S.unit X.val)
  assoc_nat f g h := S.assoc_nat f g h
  unit_nat f := S.unit_nat f

private lemma res_exact (Y) : ((restricted m he).right Y).Exact := by
  intro X A B f g h
  have a := he Y ((Z m).incl_exact h)
  exact ⟨a.monic,a.exact,a.epic⟩

private lemma res_coh : (restricted m he).Coherent := by
  apply coherent_of_ext_class AF.Exact (res_exact m he) (fun _ _ => AF.Exact.seq)
  intro F G hf hg α β h X
  obtain ⟨A,⟨q⟩⟩ := X.property
  let Y : (Z m).cat := ⟨m A, A,⟨.epi _ (IsoA.refl _).hom_epic⟩⟩
  let W : (Z m).cat := ⟨q.hi.obj, A,⟨.mono _ q.hi.incl_monic⟩⟩
  let i : Mor W Y := q.hi.incl
  let p : Mor W X := q.proj
  have co : (restricted m he).CoherentOn Y := by
    have a := ((regular_coherent N).on A).map m
    exact ⟨fun _ _ _ => a.pentagon ..,fun _ => a.triangle ..⟩
  have eq : α.app W = β.app W := by
    apply (hg.map_monic (show i.Monic from q.hi.incl_monic)).cancel.mp
    rw [← α.natural, ← β.natural, h Y co]
  apply (hf.map_epic (show p.Epic from q.proj_epic)).cancel.mp
  rw [α.natural, β.natural, eq]

include he

public theorem hall_local [RotorKit.{u,u}] {r : N → ℝ} {ℓ : Length C ℝ}
    (rank : Spigot.IsRank r) (size : ∀ X Y, ℓ (S X Y) = ℓ X * r Y)
    {X Z' : C} (hx : ∃ A, Nonempty (Sq (m A) X)) (hz : ∃ A, Nonempty (Sq (m A) Z'))
    {Y : N} {v : Spigot Y} (hv : v.Rotor r) (f : Mor (S X Y) Z') {ε : ℝ} (heps : 0 < ε) :
    ∃ (E : N) (U : Sb (S X E)) (V : Sb (S Z' E)), 0 < r E ∧
      S.Hall (S.carried f E) U V ∧
      ℓ (S X E) - ℓ.sb U + ℓ.sb V ≤ (ℓ.rk (S.insert v.val f) + ε) * r E := by
  let x : (Z m).cat := ⟨X,hx⟩
  let z : (Z m).cat := ⟨Z',hz⟩
  let T := restricted m he
  let i := (Z m).incl
  have ie : i.Exact := (Z m).incl_exact
  have spec : T.RotorSpec r (ℓ.precomp ie) :=
    ⟨rank,res_coh m he,res_exact m he,fun X Y => size X.val Y⟩
  let g : Mor (T x Y) z := f
  obtain ⟨E,U,V,pos,h,b⟩ := (RotorKit.rotor spec hv).hall g heps
  rw [Length.precomp_sb, Length.precomp_sb, Length.precomp_rk] at b
  refine ⟨E,i.sub U,i.sub V,pos,?_,b⟩
  have a := i.sub_mono h
  rw [ie.sub_push, ← (res_exact m he Y).seq_sub] at a
  change (i.map (T.carried g E)).push ((S.right Y).sub (i.sub U)) ≤ i.sub V
  rw [← ie.seq_sub]
  exact a

end OAI.NumberTheory.Langlands.ActionA
