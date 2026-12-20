module
public import OAI.NumberTheory.EllipticRank.Oscillator.Buckle
public import OAI.NumberTheory.RankCircuits.Flags.Zip

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth Obj Swatch
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx ky : Sig G} {C : HX G kx} {D : HX G ky}
  {X : C.Obj} {Y : D.Obj}

namespace Hom.Projector
variable {p : X.End}

theorem dusk_eq (h : p.Projector) {U} (a : p.image U ≤ U) :
    p.dusk U = (id X - p).image U := by
  refine le_antisymm (h.dusk_le _) (le_inf (image_le_iff.mpr fun _ e => ?_) ?_)
  · rw [Hom.sub_apply,id_apply]; exact U.sub_mem e (a (p.mem_image_of_mem e))
  · rw [← h.range_compl]; exact image_le_range ..

theorem locks_gate (h : p.Projector) (U V) : p.image (p.gate U V) ≤ p.gate U V := by
  rw [(h.gate_parts ..).1]; exact le_sup_left

end Hom.Projector

namespace CutMap
variable (f : CutMap X Y)

def Posts (p : X.End) (q : Y.End) :=
  ∀ U, q.image (f U) ≤ f (p.image U)

/-- Compatibility for two complementary images. -/
structure Sync (p : X.End) (q : Y.End) : Prop where
  cold : p.Projector
  hot : q.Projector
  positive : f.Posts p q
  negative : f.Posts (Hom.id X - p) (Hom.id Y - q)

def Gentle := ∃ b : G.R, ∀ U V, (f U).leak (f V) ≤ b * U.leak V

namespace Sync
variable {f} {p : X.End} {q : Y.End}
    (k : f.Sync p q)
include k

theorem complement : f.Sync (Hom.id X - p) (Hom.id Y - q) :=
  ⟨k.cold.compl,k.hot.compl,k.negative,by rw [sub_sub_cancel,sub_sub_cancel]; exact k.positive⟩

theorem hot_lock {U} (a : p.image U ≤ U) : q.image (f U) ≤ f U :=
  (k.positive _).trans (f.mono a)

theorem image {U} (a : p.image U ≤ U) : q.image (f U) = f (p.image U) := by
  refine le_antisymm (k.positive _) ((le_inf (f.mono a) ?_).trans (k.hot.inf_range _))
  rw [← k.hot.ker_compl]
  have d : (Hom.id X - p).image (p.image U) = ⊥ :=
    bot_unique (Hom.image_le_iff.mpr fun x h => Sub.mem_bot.mpr (by simp [k.cold.fixed h]))
  intro _ x h
  have t := k.negative (p.image U)
  rw [d,f.bot] at t
  exact Hom.mem_ker.mpr (Sub.mem_bot.mp (t (Hom.mem_image_of_mem _ h)))

theorem dusk {U} (a : p.image U ≤ U) : q.dusk (f U) = f (p.dusk U) := by
  rw [k.hot.dusk_eq (k.hot_lock a),k.cold.dusk_eq a]
  exact k.complement.image (by rw [← k.cold.dusk_eq a]; exact inf_le_left)

theorem gate {U V} (a : p.image U ≤ U) (b : p.image V ≤ V) :
    f (p.gate U V) = q.gate (f U) (f V) := by
  have h := k.cold.locks_gate U V
  rw [← k.hot.gate_self (k.hot_lock h), Hom.gate, k.image h,k.dusk h,
    (k.cold.gate_parts ..).1,(k.cold.gate_parts ..).2,Hom.gate,k.image a,k.dusk b]

end Sync

variable {I : NSA.Obj.{0}}

def forward (A : Swatch I X) : Swatch I Y := ⟨fun i => f (A.val i),by legal⟩

@[legal] theorem legal_forward : Legal (f.forward (I:=I)) := by unfold forward; legal

variable [HFinite I] [Nonempty I] [Testable I]
    {f} {A B : Swatch I X} {p : X.End} {q : Y.End}

theorem Gentle.zero (g : f.Gentle) (h : A.loss B = 0) :
    (f.forward A).loss (f.forward B) = 0 := by
  obtain ⟨b,k⟩ := g
  refine le_antisymm ?_ (loss_nonneg ..)
  calc
    _ ≤ ravg (fun i => b * (A.val i).leak (B.val i)) :=
      lift_avg_le (f:=fun i => (f (A.val i)).leak (f (B.val i))) fun _ => k ..
    _ = _ := by rw [ravg_mul _ (by legal),← loss,h,mul_zero]

theorem Gentle.like (g : f.Gentle) (h : A.Like B) :
    (f.forward A).Like (f.forward B) := ⟨g.zero h.1,g.zero h.2⟩

variable {π : I ⟶ᵢ I}

private theorem flap_like (h : A.Like B) (hp : p.Projector) (s : Function.Involutive π) :
    (A.flap p π).Like (B.flap p π) :=
  ⟨le_antisymm ((flap_loss_le _ _ hp s.bijective).trans_eq h.1) (loss_nonneg ..),
   le_antisymm ((flap_loss_le _ _ hp s.bijective).trans_eq h.2) (loss_nonneg ..)⟩

/-- Forwarding through a butterfly stage. -/
theorem Sync.flap (k : f.Sync p q) (g : f.Gentle) (a : A.Soft p) (s : Function.Involutive π) :
    (f.forward (A.flap p π)).Like ((f.forward A).flap q π) := by
  let B := (A.flap p π).flap p π
  have h : B.Like A := a.twice k.cold s

  have e : f.forward (B.flap p π) = (f.forward B).flap q π :=
    Swatch.ext fun _ => k.gate (k.cold.locks_gate ..) (k.cold.locks_gate ..)
  refine (g.like (flap_like h.symm k.cold s)).trans ?_
  rw [e]
  exact flap_like (g.like h) k.hot s

end CutMap
end OAI.NumberTheory.RankCircuits.HX
