module
public import OAI.NumberTheory.EllipticRank.Low.Lag

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable
namespace Shoot

variable {r : Reel} {q : Cold r.C} (s : Shoot q) {a b : r.sig.Wire}

attribute [local instance] topSmall

def mask (Y : s.J → r.C.Zone (core a)) (j k : s.J) :=
  if tick k ≤ tick j then Y k else ⊥

@[legal] theorem legal_mask : Legal (@mask r q s) := by unfold mask; legal

def plate (Y : s.J → r.C.Zone (core a)) (j : s.J) :=
  (Zone.pi (s.mask Y j)).image (Knobs.codiag _ _)

@[legal] theorem legal_plate : Legal (@plate r q s) := by unfold plate; legal

def develop (Y : s.J → r.C.Zone (core a)) (hY : Legal Y) : Film s.hall a :=
  Film.showFrames (fun j => (s.plate Y j ⊓ (bay a).num) ⊔ (bay a).den)
    (by legal) (fun _ => le_sup_right) (fun _ => sup_le inf_le_right (bay a).le)

theorem develops {Y : s.J → r.C.Zone (core a)} (hY : Legal Y) :
    s.Rising (s.develop Y hY) := by
  intro i j le
  have m (k) : s.mask Y i k ≤ s.mask Y j k := by
    unfold mask; split
    · rename_i h; rw [ite_eq_left (h.trans le)]
    · exact bot_le
  have p : s.plate Y i ≤ s.plate Y j := Zone.image_mono _ (Zone.pi_mono m)
  exact sup_le_sup (inf_le_inf p le_rfl) le_rfl

theorem le_plate {Y : s.J → r.C.Zone (core a)} (hY : Legal Y) (j) :
    Y j ≤ s.plate Y j := by
  refine Zone.le_iff.mpr fun x hx => Zone.mem_image.mpr
    ⟨r.C.act (Knobs.single (fun _ => core a) j) x, ?_, ?_⟩
  · rw [Zone.mem_pi]
    intro i; by_cases e : i = j
    · subst i; rw [Pin.eval_act_single_self,mask,ite_eq_left le_rfl]
      exact hx
    · rw [Pin.eval_act_single_of_ne e]; simp
  · rw [← HX.act_comp,Knobs.Coherent.codiag_single,HX.act_id]

theorem positive {Y : s.J → r.C.Zone (core a)} (hY : Legal Y)
    {U : Film s.hall a} (e : Y = U.frame) (h : s.Rising U) :
    s.develop Y hY = U := by
  subst Y
  apply Film.byFrame
  intro j
  have e : s.plate U.frame j = U.frame j := by
    refine le_antisymm ?_ (s.le_plate hY j)
    refine le_trans ?_ (Zone.image_codiag_le s.J (U.frame j))
    refine Zone.image_mono _ (Zone.pi_mono (fun k => ?_))
    unfold mask; split
    · exact h ‹_›
    · exact bot_le
  change (s.plate U.frame j ⊓ _ ⊔ _) = _
  rw [e]
  erw [inf_eq_left.mpr (U.hi j),sup_eq_left.mpr (U.lo j)]

def Negative {I : NSA.Obj.{3}} {A : I → r.sig.Wire}
    (Y : ∀ i, s.J → r.C.Zone (core (A i))) : Prop :=
  ∀ ⦃K : NSA.Obj.{3}⦄ (u : K → I), IsInternal u →
    ∀ j : K → s.J, IsInternal j →
      q.Fast (fun k => s.budget (j k)) (fun k => Y (u k) (j k))

theorem leg {I : NSA.Obj.{3}} {A : I → r.sig.Wire}
    {Y : ∀ i, s.J → r.C.Zone (core (A i))} (hY : s.Negative Y) (i) :
    Legal (Y i) := by
  legal_intro P j hj
  exact plot_iff_legal.mpr (hY (fun _ => i) (by is_internal) j hj.internal).legal

theorem stock {I : NSA.Obj.{3}} {P : Probe} (g : I → P) (A : P → r.sig.Wire)
    {Y : ∀ i, s.J → r.C.Zone (core (A (g i)))} (hY : s.Negative Y)
    (hg : IsInternal g) (hA : Legal A) :
    s.spool.Stock (fun i => s.lag (s.develop (Y i) (s.leg hY i))) := by
  refine Spool.lag_stock g A ?_ (fun _ => le_rfl) (fun _ => s.develops _) hg
  intro K u hu j hj
  have pile := q.toCompiler.fast_pi _
    (fun p (_ : s.J) => core (A p)) (fun k => s.mask (Y (u k)) (j k))
    (fun k => s.pos_budget (j k))
    (by
      intro M v hv k hk
      refine q.piece (fun m => tick (k m) ≤ tick (j (v m))) ?_ ?_ ?_
        (hY _ (hu.comp hv) k hk.internal)
        ((q.bot (a := fun p => core (A p)) (by legal)).pull _ (hg.comp (hu.comp hv)))
      · obtain ⟨_,rfl⟩ := hk.internal; obtain ⟨_,rfl⟩ := hj; obtain ⟨_,rfl⟩ := hv; is_internal
      · intro m e; exact ⟨ite_eq_left e,s.old e⟩
      · intro m e; exact ⟨ite_eq_right e,s.pos_budget _⟩) (hg.comp hu)
  have push := pile.image _ _ (fun p => core (A p)) (fun _ => Knobs.codiag _ _) (hg.comp hu)
  have hi := (s.wall hA).2 _ (hg.comp hu) j hj
  have lo := (s.wall hA).1 _ (hg.comp hu) j hj
  have restrict := push.inf _ (fun p => core (A p)) (hi.relax (by intro; linarith)) (hg.comp hu)
  have final := restrict.sup _ (fun p => core (A p)) (lo.relax (by intro; linarith)) (hg.comp hu)
  exact final.relax (by intro k; change _ ≤ s.budget (j k) + 64; linarith)

end Shoot
