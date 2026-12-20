module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Reception
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Cleat
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Rigging
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Basin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory Gate Gems FQ Spectrum
open Flow (Test)

namespace Production
variable {P : Production} {p : Nat.Primes} {A : P.Port p}
    {R S U : P.Shape} {x : P.Ore R} {r : Voice R}

lemma heard_of_comp (f : U.Hom S) (g : R.Hom U) {i j : (P.floor x).Ω}
    (h : P.hear x g i = P.hear x g j) :
    P.hear x (f.comp g) i = P.hear x (f.comp g) j :=
  funext fun k => congrArg f (congrFun h k)

lemma Relay.blind (hp : p ∈ P.primes)
    {u : Voice U} {g : R.Hom U} {mask : P.frame.K.V → Prop} {a : P.frame.Cmd r}
    (e : P.Relay g a (P.frame.blind u mask))
    {v : FinEmb P.K p} (m : mask (P.emb hp v)) :
    P.earshot x a v = Test.exact P.scanTime (P.hear x g) := by
  rw [e.heard hp,Frame.blind,ite_eq_left m,Test.exact_shift,
    Test.exact_retime,Test.exact_pull,zero_add,mul_comm]
  rw [show ⇑u.cast ∘ u.code ∘ P.hear x g = P.hear x g from funext fun _ => u.cast_code _]
  rfl

namespace Trial

lemma from_exact {I T : Type} [Finite I]
    (D : P.Trial A x T)
    {y : (P.floor x).Ω → T → I → 𝓞 P.K}
    {α : Type} {g : (P.floor x).Ω → α}
    (m : Flow.Read.exact P.scanTime g ∈ D.t)
    (fact : Function.FactorsThrough y g) :
    D.val y ∈ A.sea I D.c := by
  let := Fintype.ofFinite I
  refine (P.reads le_rfl (y · D.seat) D.c.v D.w).mp ?_ _ _ D.mem
  obtain ⟨u,rfl⟩ := (Function.factorsThrough_iff y).mp fact
  intro i r _
  rw [Ray.heard]
  simpa only [sub_zero] using! D.att.exact (Test.mem_add.mpr (.inl m))
    ((A.P D.c.v).tone (fun a => P.kit.coord I (u a D.seat)) r)
    ((P.horn A D.c.v).ray i).label

end Trial

namespace Panel
variable (F : P.Panel S) (D : P.Trial A x F.Seats)

/-- A color at a trial (sample of replayed line). -/
def wave (f : R.Hom S) : D.c.Vec P.L :=
  D.val (fun i j => F.voiced x f i j.1 j.2)

lemma wave_earth (f) : F.wave D f ∈ A.earth P.L D.c :=
  D.c.P.blend_O _ _

lemma wave_from {α : Type} {l : (P.floor x).Ω → α}
    (m : Flow.Read.exact P.scanTime l ∈ D.t)
    {f} (fact : Function.FactorsThrough (P.hear x f) l) :
    F.wave D f ∈ A.sea P.L D.c := by
  unfold wave voiced
  refine D.from_exact m fun _ _ e => ?_
  simp only [Function.comp_apply,fact e]

lemma wave_tap (hp : p ∈ P.primes) {f}
    (s : D.Sees (P.frame.tap r f)) :
    F.wave D f ∈ A.sea P.L D.c := by
  rw [Trial.Sees,P.tap_heard hp] at s
  exact F.wave_from D (s _ (Test.mem_exact.mpr rfl)) (fun _ _ => id)

lemma wave_mask (hp : p ∈ P.primes)
    {u : Voice U} {g : R.Hom U} {mask : P.frame.K.V → Prop} {a : P.frame.Cmd r}
    (e : P.Relay g a (P.frame.blind u mask))
    (s : D.Sees a) (m : mask (P.emb hp D.c.v)) (f : U.Hom S) :
    F.wave D (f.comp g) ∈ A.sea P.L D.c := by
  rw [Trial.Sees,e.blind hp m] at s
  exact F.wave_from D (s _ (Test.mem_exact.mpr rfl)) (fun _ _ => heard_of_comp f g)

lemma wave_halyard (g : R.Hom F.Sock) (a) :
    D.val (P.audibleTapes x g (F.halyard a)) =
      F.wave D ((F.spool a).comp g) := by
  unfold wave
  refine congrArg D.val (funext fun i => funext fun j => ?_)
  exact P.encode.symm_apply_apply _

abbrev left (g : R.Hom (F.Sock.prod F.Sock)) (a) :=
  (F.spool a).comp ((LinearMap.fst ..).comp g)

abbrev right (g : R.Hom (F.Sock.prod F.Sock)) (a) :=
  (F.spool a).comp ((LinearMap.snd ..).comp g)

lemma wave_zip (f g : R.Hom S) :
    D.val (fun i j => Sum.elim (F.voiced x f i j.1 j.2) (F.voiced x g i j.1 j.2)) =
      Atlas.zip (F.wave D f) (F.wave D g) := by
  ext (_|_) <;> simp [wave,Trial.val,Atlas.zip,blend_apply]

lemma wave_braces (g : R.Hom (F.Sock.prod F.Sock)) (a) :
    D.val (P.audibleTapes x g (F.braces a)) =
      Atlas.zip (F.wave D (F.left g a)) (F.wave D (F.right g a)) := by
  rw [← wave_zip]
  refine congrArg D.val (funext fun i => funext fun j => ?_)
  exact (P.kit.coord _).symm_apply_apply _

end Panel
end Production

end OAI.NumberTheory.EllipticRank.Casting
