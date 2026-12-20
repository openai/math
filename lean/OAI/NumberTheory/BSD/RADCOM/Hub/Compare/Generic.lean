module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.AbelUpTo
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.GenericSpec
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.Spec
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Subcarpet
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Square
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Extending generic comparisons

Create two displays of a common carpet; simulation gives a
sheet with chosen operations on symbols, and two maps to the
generic categories. The first witnesses its target is an
abelization; factor the other through it, up to iso. Then
strictify.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open OAI.NumberTheory.HeckeWeil.AR Arr

variable {C D E : Sheet} [D.Length] [E.Length]

def ExactLengths (F : D.Map E) [F.PP] (X : D.Ob) : Prop :=
  ∀ ⦃U⦄, U ≤ X.full → len (F.cut U) = len U

variable [C.Length] {F : D.Map E} [F.Total] [F.PP]

lemma ExactLengths.of_mono {f : D.Arr} (h : ExactLengths F f.tgt)
    (m : f.Mono) : ExactLengths F f.src := by
  intro U hu
  have h' := h (f.map_le_full U)
  have le : F.cut U ≤ (F.arr f).src.full := by
    rw [src_arr]
    exact F.cut_le_full (by wt) hu
  rwa [F.cut_mapT hu, (F.mono_arrT m).len_map le, m.len_map hu] at h'

lemma ExactLengths.rk {X} (h : ExactLengths F X) :
    (F.ob X).rk = X.rk := by
  have k := h le_rfl
  rw [F.cut_full (by wt)] at k
  exact k

lemma ExactLengths.rk_epi {f : D.Arr} (h : ExactLengths F f.src)
    (e : f.Epi) : (F.ob f.tgt).rk = f.tgt.rk := by
  have s := (F.arr f).len_add_ker
  rw [← F.cut_kerT, h f.ker_le_full, (F.epi_arrT e).len_eq,
    tgt_arr, src_arr, h.rk, ← f.len_add_ker, e.len_eq] at s
  exact add_right_cancel s

variable (j : C.Map D) (k : C.Map E) [j.Total] [j.PP] [j.Embeds] [j.Spans]
  [k.Total] [k.PP] [j.LengthPreserving] [k.LengthPreserving]

omit [j.Total] in
lemma rk_of_factor (η : (F.comp j).Trans k) (hi : η.IsIso) (hr : η.Respects)
    (Z : D.Ob) :
    (F.ob Z).rk = Z.rk := by
  obtain ⟨X,d,P,i,p,hi',m,hp,e⟩ := j.presents Z
  have h : ExactLengths F (j.ob X) := by
    intro V hv
    obtain ⟨U,hu,rfl⟩ := CutSurj.cut_surj _ d V hv
    rw [j.len_cut d hu, ← k.len_cut (by wt) hu, ← hr.map_cut (by wt) hu]
    symm
    apply (hi X (by wt)).mono.len_map
    rw [Trans.src_app]
    exact (F.comp j).cut_le_full (by wt) hu
  rw [← hi'.tgt] at h
  have hp' := h.of_mono m
  rw [hi'.src, ← hp.src] at hp'
  rw [← hp.tgt]
  exact hp'.rk_epi e

variable [C.Tensor] [C.Rectangle] [C.PureRects]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Biexact] [D.Tag] [D.StrictZero] [D.FreeShape]
      [E.Ab] [E.Tensor] [E.Rectangle] [E.Biexact] [E.Tag] [E.StrictZero]
      [j.Sym] [j.Rect] [k.Sym] [k.Rect]

lemma extend_strict [AbelUpToTheory] :
    ∃ (G : D.Map E) (_ : G.Total) (_ : G.PP) (_ : G.Sym) (_ : G.Strict)
      (η : (G.comp j).Trans k),
      η.IsIso ∧ η.Monoidal ∧ η.Respects ∧ (∀ X, (G.ob X).rk = X.rk) := by
  obtain ⟨g,gt,gp,gs,η,yi,ym,yr⟩ := AbelUpToTheory.extend j k
  obtain ⟨G,t,p,s,d,ε,ei,em⟩ := g.strictify_simple
  let θ := ε.inv ei (by intros; wt)
  have θi : θ.IsIso := Trans.isIso_inv _ _
  let ζ := η.comp (θ.pre j)
  have zi : ζ.IsIso := yi.comp (θi.pre _)
  have zr : ζ.Respects := yr.comp (θi.respects.pre _)
  exact ⟨G,t,p,s,d,ζ,zi,ym.comp ((em.inv _ _).pre _),zr,rk_of_factor j k ζ zi zr⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map

namespace OAI.NumberTheory.BSD.RADCOM.Carpet.View
open Sheet Coh OAI.NumberTheory.BSD.RADCOM.Log

variable {I : Type 1} {P : Carpet (studio I)}
  {W : Coh} [W.Strict] {A : W.Anchors I} (v : P.View A)

def display : P.toSeed.Display W.G where
  obj := A.host
  arr := A.arr
  cut := v.cut
  arr_on := A.on_arr
  arr_id _ := by simp [A.arr_eq, A.host_eq]
  arr_comp _ _ := by simp [A.arr_eq]
  arr_add _ _ := by simp [A.arr_eq]
  cut_top := v.top
  cut_bot := v.bot
  cut_inf := v.inf
  cut_map := v.map
  cut_comap := v.comap

lemma strict : v.display.Strict := by
  constructor
  · exact A.host_plus
  all_goals simp [display, A.arr_eq, A.host_eq]

lemma realizes : P.Realizes v.display := by
  constructor
  · exact A.host_one
  · exact A.host_mul
  · simp [display, A.arr_eq, A.host_eq]
  · simp [display, A.arr_eq]
  · exact v.right

lemma exactCopy (h : v.Exact) : v.display.ExactCopy :=
  ⟨v.cut_le_cut, h.surj⟩

lemma fromSimulation [SimulationTheory]
    {C : Sheet} [C.Tensor] [C.Rectangle] [C.PureRects] [C.Length]
    (d : P.toSeed.Display C) (hs : d.Simulation) (hz : d.obj (studio I).zero = 0)
    (hr : P.Realizes d) (hl : P.PreservesLen d) :
    ∃ (F : C.Map W.G) (_ : F.Total) (_ : F.PP) (_ : F.Sym)
      (_ : F.StrictMul) (_ : F.StrictAdd) (_ : F.Rect) (_ : F.LengthPreserving),
      d.Relates v.display F := by
  obtain ⟨F,p,s,t,m,r,h⟩ :=
    SimulationTheory.universal P d v.display hs hr v.realizes
  have l : P.PreservesLen v.display := fun {_} => v.len_cut
  exact ⟨F,t,p,s,m,h.strictAdd hs v.strict (h.ob_zero hz A.host_zero),r,
    preservesLen_map _ h hs hl l,h⟩

lemma spans [W.Trimmed] {C : Sheet} {d : P.toSeed.Display C} (cover : A.Covers)
    {F : C.Map W.G} [F.Total] [F.PP] (h : d.Relates v.display F) :
    F.Spans := by
  constructor
  intro X
  obtain ⟨B,lo,hi,f,hb,_,on,i⟩ := Trimmed.interval X
  obtain ⟨x,g,hg,j⟩ := cover hb.bundle
  let Y := W.η.ob B
  have hm : (W.η.arr g).inv :ₒ Y ⟶ v.display.obj x := by
    simp [Y,hg.src,hg.tgt,display,Anchors.host]
  have mj := (W.η.iso_arrT j).inv.mono
  refine ⟨d.obj x, F.dom_all _, Y.sub hi,
    (W.η.arr g).inv ⊚ Y.incl hi, f ⊚ (Y.sub hi).proj ((Y.incl hi).comap lo),
    ?_,mj.comp (Y.mono_incl hi) (by wt), ?_, ?_⟩
  · rw [h.ob]; exact hm.comp (Y.incl_on hi)
  · exact on.comp ((Y.sub hi).proj_on _)
  · exact i.epi.comp ((Y.sub hi).epi_proj _) (by rw [Ob.tgt_proj,on.src]; rfl)

end OAI.NumberTheory.BSD.RADCOM.Carpet.View

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Trans

lemma app_plus_aux {C D : Sheet} {F G : C.Map D} [F.Total] [G.Total]
    [F.StrictAdd] [G.StrictAdd] (η : F.Trans G) (X Y) :
    η.app (X ⊞ Y) = η.app X ⊞ η.app Y := by
  have h := η.addator_app (F.dom_all X) (F.dom_all Y)
  rwₒ [G.addator_eq_id, F.addator_eq_id, Arr.id_comp, Arr.comp_id] at h
  exact h

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Trans

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Carpet

public theorem genericViaTheory [AbelUpToTheory] [SimulationTheory] :
    GenericViaTheory where
  generic {I W V} _ _ _ _ _ _ {A B} p cover := by
    obtain ⟨P,pure,v,hv⟩ := A.exists_full_carpet
    obtain ⟨C,t,r,l,d,pureC,_,_,sim,zero,real,len⟩ :=
      SimulationTheory.simulation P pure
    let w := v.push p
    obtain ⟨j,jt,jp,js,jm,ja,jr,jl,hj⟩ := v.fromSimulation d sim zero real len
    obtain ⟨k,kt,kp,ks,km,ka,kr,kl,hk⟩ := w.fromSimulation d sim zero real len
    have emb := hj.embeds sim (v.exactCopy hv)
    have span := v.spans cover hj
    obtain ⟨g,gt,gp,gs,gd,η,yi,ym,yr,rk⟩ := Sheet.Map.extend_strict j k
    refine ⟨g,gt,gp,gs,gd,rk, ⟨{
      iso x := η.app (d.obj x)
      on x := ?_
      isIso x := yi _ (by wt)
      one := ?_
      plus := ?_
      mul := ?_
      cut := ?_
    }⟩⟩
    · have h := η.on (d.obj x)
      rw [Sheet.Map.comp_ob, hj.ob, hk.ob] at h
      exact h
    · have e : d.obj 1 = 1 := real.obj_one
      rw [e, ym.app_one]
    · intro x y
      have e : d.obj (x ⊞ y) = _ := sim.obj_plus x y
      rw [e, η.app_plus_aux]
    · intro x y
      rwₒ [real.obj_mul, ym.app_mul]
    · intro x U hu
      obtain ⟨a,rfl⟩ := hv.surj hu
      have le : d.cut a ≤ (d.obj x).full := by
        rw [← d.cut_top, sim.cut_le]
        exact le_top
      have e := yr.map_cut (by wt) le
      rw [Sheet.Map.comp_cut, hj.cut, hk.cut] at e
      exact e

end OAI.NumberTheory.BSD.RADCOM.Coh
end
