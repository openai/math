module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Degree
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Credentials
import OAI.NumberTheory.Langlands.LatticeModifications.RedeemGap

/-!
# URI graduation from epochs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

namespace Origin

open Anchor _root_.Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open Notary
open scoped _root_.Topology

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {o : Outpost B}
variable {l : S.Scope o.p} {a : S.QuakeShape} {I : Type} {W : I → WireSys B.N}

variable (z : Origin l a) (f : Pose l) (x : ℕ)

open Almanac

variable (r s : Mission.Run W o l (fun _ => a))

abbrev claim (t : Terrain l (fun _ => a)) : Claim S W :=
  ⟨o,l,fun _ => a,x,r,t,z.fleck f x _,f.price⟩

/-- Paired claims lead each other on one epoch. -/
def Paired (U : UFrame I) (w : I → Sigils) : Prop :=
  ∃ A : Badges, A.Nonempty ∧ ∃ (g : I → Badge → ℕ),
    (∀ᶠ i in U.f, w i = A.withZoom (g i)) ∧
    ∃ t t', (z.claim f x r t).Peer U g A (z.claim f x s t')

variable {z f x r s} {U : UFrame I} {w : I → Sigils}
variable {g : I → Badge → ℕ} {A : Badges} {t : Terrain l (fun _ => a)}

lemma grade_of_redeems (v : (z.claim f x r t).Valid U g A) (ne : A.Nonempty)
    {p : ∀ i, B.Cuts S (W i) (A.withZoom (g i))}
    (h : (z.claim f x r t).Redeems U g A p) :
    z.Grade f x r U (fun i => A.withZoom (g i)) p :=
  Terrain.tendsto_signet v.redeemable ne v.live.valid.flight
    ((v.redeems (v.live.works.takes p)).mp h)


lemma Grade.congr_word {w' : I → Sigils} (p : ∀ i w, B.Cuts S (W i) w)
    (hw : w =ᶠ[U.f] w') (h : z.Grade f x r U w (fun i => p i (w i))) :
    z.Grade f x r U w' (fun i => p i (w' i)) := by
  refine Tendsto.congr' ?_ h
  refine ((r.down U).tendsto'.eventually hw).mono fun j hj => ?_
  exact congrArg (fun w => z.miss f x (r.site j) w ((r j.1).lift (p j.1 w) j.2))
    (show w j.1 = w' j.1 from hj)

lemma grade_of_average {J : Type} {L : UFrame J} {e : J → UFrame I}
    (k : Averages L e U) {p} (h : ∀ᶠ j in L.f, z.Grade f x r (e j) w p) :
    z.Grade f x r U w p := by
  refine tendsto_def.mpr fun _ ha => ?_
  change ∀ᶠ _ in (r.during U).f, _
  refine U.eventually_bind.mpr (k.mpr (h.mono fun j hj => ?_))
  exact (e j).eventually_bind.mp (tendsto_def.mp hj _ ha)

lemma Paired.grade (h : z.Paired f x r s U w) :
    let p := fun i => z.double f x (r i) (s i) (w i)
    z.Grade f x r U w p ∧ z.Grade f x s U w p := by
  obtain ⟨A,ne,g,hw,t,t',k⟩ := h
  obtain ⟨a,b⟩ := k.twin_redeems ne
  let p := fun i => z.double f x (r i) (s i)
  have hw' : (fun i => A.withZoom (g i)) =ᶠ[U.f] w := EventuallyEq.symm hw
  exact ⟨Grade.congr_word p hw' (grade_of_redeems k.fst ne a),
    Grade.congr_word p hw' (grade_of_redeems k.snd ne b)⟩

lemma Paired.symm (h : z.Paired f x r s U w) : z.Paired f x s r U w := by
  obtain ⟨A,ne,g,hw,t,t',k⟩ := h
  exact ⟨A,ne,g,hw,t',t,k.symm⟩

lemma Paired.self (h : z.Paired f x r s U w) : z.Paired f x r r U w := by
  obtain ⟨A,ne,g,hw,t,t',k⟩ := h
  exact ⟨A,ne,g,hw,t,t,k.fst,k.fst,k.forward.self,k.forward.self⟩

/-- Paired epochs graduate the poses. -/
lemma graduate (h : Across U fun V => z.Paired f x r s V w) :
    z.Degree f x r s U w := by
  obtain ⟨_,_,_,k,h⟩ := h
  refine ⟨grade_of_average k (h.mono fun _ a => a.self.grade.1),
    grade_of_average k (h.mono fun _ a => a.symm.self.grade.1),
    (fun i => z.double f x (r i) (s i) (w i)),
    grade_of_average k (h.mono fun _ a => a.grade.1),
    grade_of_average k (h.mono fun _ a => a.grade.2)⟩

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
