module
public import OAI.NumberTheory.EllipticRank.Oscillator.Marina
public import OAI.NumberTheory.EllipticRank.Oscillator.Pocket
public import OAI.NumberTheory.EllipticRank.Oscillator.Press
public import OAI.NumberTheory.EllipticRank.Oscillator.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

open Station.Scope Butterfly HX.Swatch

variable (z : Archive)

@[internal] def mouth : Addr z.E ⟶ᵢ Span z.E :=
  ★(fun x => (x.2.1,x.1.1))

theorem mouth_avg {f : Span z.E → z.main.G.R} (h : Legal f) :
    ravg (fun x => f (z.mouth x)) = ravg f := by
  let e : HEquiv (Addr z.E) (Span z.E ×ᵢ Leaf.EPR z.E ×ᵢ Extra z.E) :=
    ★(⟨fun x => ((x.2.1,x.1.1),x.1.2,x.2.2),
      fun y => ((y.1.2,y.2.1),y.1.1,y.2.2),fun _ => rfl,fun _ => rfl⟩)
  have l (x) : z.mouth x = ifst (e x) := by standardize; rfl
  simp_rw [l]
  rw [ravg_reindex e (by legal) (by
    unfold Function.Bijective Function.Injective Function.Surjective
    std_named [q := e]
    exact Equiv.bijective q) (f:=fun y => f (ifst y)) (by legal),
    ravg_prod (by legal)]
  simp

@[internal] def taw : HPerm z.main.coords :=
  ★(⟨fun ((v,u,((b,k),r)),a) => ((v,u,((a,k),r)),b),
     fun ((v,u,((b,k),r)),a) => ((v,u,((a,k),r)),b),
     fun _ => rfl,fun _ => rfl⟩)

variable (p : z.main.Scope)

abbrev Ferry := Inkpot p (Span z.E)

def fleet (F : z.Ferry p) : Inkpot p (Addr z.E) :=
  ⟨⟨fun x => F.val.val (z.mouth x),by legal⟩,fun _ => F.property _⟩

@[legal] theorem legal_fleet : Legal (z.fleet p) := by unfold fleet; legal

variable [z.main.C.FullStock]

def loom : z.marina.Loom p := Classical.choice (z.marina.wing p).has_press

/-- Paving before swap. -/
def armada (F : z.Ferry p) := z.marina.pave (z.loom p) (z.fleet p F)

/-- Paving after swap. -/
def canal (F : z.Ferry p) := (p.tint z.taw).image (z.armada p F)

@[legal] theorem legal_canal : Legal (z.canal p) := by unfold canal armada; legal

theorem canal_flat (x : p.tape.Sub) (t : p.Tight x) :
    z.canal p (Inkpot.flat _ x t) = x := by
  have e : z.armada p (Inkpot.flat _ x t) = x := z.marina.pave_flat (z.loom p) x t
  rw [canal,e]; exact t.tint_fix _ (fun _ => rfl)

theorem canal_dim (F : z.Ferry p) : (z.canal p F).dim = F.val.vol := by
  rw [canal,HX.Obj.Iso.dim_image,armada,Pier.pave_dim]
  exact z.mouth_avg (f:=fun x => (F.val.val x).dim) (by legal)

theorem canal_leak (F H : z.Ferry p) : (z.canal p F).leak (z.canal p H) = F.val.loss H.val := by
  rw [canal,canal,HX.Obj.Iso.leak_image,armada,armada,Pier.pave_leak]
  exact z.mouth_avg (f:=fun x => (F.val.val x).leak (H.val.val x)) (by legal)

/-- Button for a tag (with scratch). -/
theorem canal_button (F : z.Ferry p) {I : NSA.Obj.{0}} (tag : Span z.E ⟶ᵢ I)
    (e : ∀ i j, tag i = tag j → F.val.val i = F.val.val j) :
    p.Buttoned (z.scrKey tag) (z.canal p F) := by
  obtain ⟨d,hd,bits⟩ := z.marina_short

  let k : Addr z.E ⟶ᵢ I := ★[f := z.mouth](fun a => tag (f a))
  have h (a) : k a = tag (z.mouth a) := by standardize; rfl
  have g := z.marina.pocket k (z.loom p) (z.fleet p F)
    (fun i j a => e _ _ (by rwa [← h,← h])) d hd bits z.marina_wide.1 z.marina_wide.2
  refine g.tint_key z.taw fun i j c => ?_
  simp only [Pier.pocketKey,h,Pier.addr,Pier.guest]
  change ipair (tag (z.mouth (ifst (z.berth i)))) (ifst (isnd (z.berth i))) =
    ipair (tag (z.mouth (ifst (z.berth j)))) (ifst (isnd (z.berth j)))
  standardize with c; exact c

theorem canal_eq (F : z.Ferry p)
    (e : ∀ i j, isnd i = isnd j → F.val.val i = F.val.val j) :
    z.canal p F = z.armada p F := by
  have h := z.canal_button p F (actorTag z.E)
    (fun i j a => e i j (by standardize with a; exact a))
  have g := h.tint_fix z.taw⁻¹ (by intro; standardize; rfl)
  rw [← g,tint_inv,canal,HX.Obj.Iso.inv_image_image]

end OAI.NumberTheory.RankCircuits.Archive
