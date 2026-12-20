module
public import OAI.NumberTheory.EllipticRank.Low.Cans
public import OAI.NumberTheory.EllipticRank.Low.Wealth

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj

section
variable {G : Scale} {K : Sig G} {C : HX G K} [C.Wealth]
    {P : Probe} {A : P → K.Wire}

private theorem clip {I : Obj.{3}} {g : I → P} (hg : IsInternal g) (hA : Legal A)
    {U : ∀ i, C.Zone (A (g i))} (hU : C.rplot U)
    {V W : ∀ p, C.Zone (A p)} (hV : Legal V) (hW : Legal W) :
    C.rplot (fun i => U i ⊓ V (g i) ⊔ W (g i)) := by
  have m := Wealth.prod g hg hA hA hU (Wealth.pull g hA.petit ((Wealth.probe hA).mpr hV) hg)
  have k := (Wealth.imageKer g (fun _ => Knobs.sub _) hg (by legal) hA (by legal) m).2
  have inf := (Wealth.imageKer g (fun _ => Knobs.fst _ _) hg (by legal) hA (by legal) k).1
  have n := Wealth.prod g hg hA hA inf (Wealth.pull g hA.petit ((Wealth.probe hA).mpr hW) hg)
  exact (Wealth.imageKer g (fun _ => Knobs.add _) hg (by legal) hA (by legal) n).1

theorem mint_sub (X : P → C.Obj) (hX : Legal X)
    (h : Minted (fun p => C.Zone (X p).wire)) :
    Minted (fun p => (X p).Sub) := by
  obtain ⟨m⟩ := h
  let F p t : (X p).Sub :=
    ⟨m.get p t ⊓ (X p).num ⊔ (X p).den, le_sup_right,sup_le inf_le_right (X p).le⟩
  have e {p t} {x : (X p).Sub} (h : x.zone = m.get p t) : x = F p t := by
    apply Sub.zone_injective
    change _ = m.get p t ⊓ _ ⊔ _
    rw [← h,inf_eq_left.mpr x.hi,sup_eq_left.mpr x.lo]
  exact ⟨{
    T := _
    ne := m.ne
    get := F
    surj := fun p x => let ⟨_,k⟩ := m.surj p x.zone; ⟨_,(e k.symm).symm⟩
    rich := fun _ _ hg hk =>
      let ⟨a,b⟩ := rich_zone_iff.mp (m.rich _ _ hg hk)
      rich_sub_iff.mpr (rich_zone_iff.mpr ⟨a,clip (A := fun p => (X p).wire)
        (V := fun p => (X p).num) (W := fun p => (X p).den) hg (by legal) b (by legal) (by legal)⟩)
    lift := fun _ _ hg hx =>
      let ⟨_,hk,w⟩ := m.lift _ _ hg (rich_sub_iff.mp hx)
      ⟨_,hk,funext fun i => e (congrFun w i)⟩
    }⟩
end

variable {r : Reel} {h : Hall r} {s : Spool h} {a : r.sig.Wire}
    {t : Tune r.G r.L} [Sized h t] [s.Ready t]

theorem Screens.cheap (u : (s.low t).Zone a) : ∃ U, s.Cheap U ∧ Screens U u :=
  let ⟨_,e⟩ := Screens.exists_rep u
  let ⟨_,hU,w⟩ := e.dubs
  ⟨_,hU,e.change w.symm⟩

theorem Spool.Shelf.mint [(s.low t).Wealth] {P : Probe} {A : P → r.sig.Wire}
    (m : s.Shelf A) (hA : Legal A) :
    Minted (fun p => (s.low t).Zone (A p)) :=
  ⟨{ T := _
     ne := m.ne
     get := fun p k => s.project t (m.give p k) (m.cheap p k).dubs
     rich := fun g _ hg hk => rich_zone_iff.mpr ⟨hA.petit.pull g hg,
       Screens.rplot.mpr ⟨_,m.stock _ _ hg hk,fun _ => s.screens ..⟩⟩
     surj := fun p u =>
       let ⟨_,hU,e⟩ := Screens.cheap u
       let ⟨k,a⟩ := m.get_lag p hU
       ⟨k,(s.screens ..).unique (a.symm ▸ e.lag hU.script)⟩
     lift := fun _ _ hg hx =>
       let ⟨_,hU,e⟩ := Screens.rplot.mp (rich_zone_iff.mp hx).2
       let ⟨_,hk,w⟩ := m.cover _ hg hU
       ⟨_,hk,funext fun i => ((s.screens ..).unique
         ((w i).symm ▸ (e i).lag (hU.script i))).symm⟩
    }⟩

variable {q : Cold r.C} (S : Shoot q)

abbrev Shoot.ice := S.spool.low S.meter

instance : S.ice.FullStock :=
  letI := S.spool.wealth S.meter S.low
  { minted := fun X hX =>
      let ⟨m⟩ := S.shelf (A := fun p => (X p).wire) (by legal)
      mint_sub _ hX (m.mint (by legal)) }
