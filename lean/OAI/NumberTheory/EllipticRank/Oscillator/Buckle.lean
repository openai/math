module
public import OAI.NumberTheory.EllipticRank.Oscillator.Swatch

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Swatch
open NSA Growth Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj}
  {I : NSA.Obj.{0}}

/-- Butterfly stage. -/
def flap (A : Swatch I X) (p : X.End) (π : I ⟶ᵢ I) : Swatch I X :=
  ⟨fun i => p.gate (A.val i) (A.val (π i)), by legal⟩

@[simp] theorem flap_val (A : Swatch I X) (p : X.End) (π : I ⟶ᵢ I) (i) :
    (A.flap p π).val i = p.gate (A.val i) (A.val (π i)) := rfl

@[legal] theorem legal_flap : Legal (flap (I:=I) (X:=X)) := by unfold flap; legal

variable [HFinite I] [Nonempty I] [Testable I]

theorem spin {π : I ⟶ᵢ I} (bij : Function.Bijective π) (f g : I → G.R)
    (a : Legal f := by legal) (b : Legal g := by legal) :
    ravg (fun i => f i + g (π i)) = ravg (fun i => f i + g i) := by
  rw [ravg_add a (by legal), ravg_reindex π (by legal) bij b, ravg_add a b]

theorem flap_vol (A : Swatch I X) {p : X.End} (hp : p.Projector)
    {π : I ⟶ᵢ I} (bij : Function.Bijective π) :
    (A.flap p π).vol = A.vol := by
  simp only [vol,flap_val,hp.gate_dim]
  rw [spin bij (fun i => (p.image (A.val i)).dim) (fun i => (p.dusk (A.val i)).dim)]
  simp only [Hom.save_dim]

omit [HFinite I] [Nonempty I] [Testable I] in
private theorem mirror {p : X.End} {f g : X ⟶ₕ Y} (e : g.comp p = f.comp p)
    {U : X.Sub} (h : ∀ {x : X.El ⊤}, x ∈ₕ U → p x = x) :
    g.image U ≤ f.image U := by
  refine Hom.image_le_iff.mpr fun x hx => Hom.mem_image.mpr ⟨x,hx,?_⟩
  rw [← h hx,← Hom.comp_apply,← e,Hom.comp_apply]

variable {p : X.End} {q : Y.End} {π : I ⟶ᵢ I}

/-- Leak through a stage if transporting the lane maps in parallel. -/
theorem map_flap (A : Swatch I X) (B : Swatch I Y)
    (hp : p.Projector) (bij : Function.Bijective π)
    (f g : Lane I X Y)
    (comm : ∀ i, (f.val i).comp p = q.comp (f.val i))
    (lo : ∀ i, (g.val i).comp p = (f.val i).comp p)
    (hi : ∀ i, (g.val i).comp (Hom.id X - p) = (f.val (π i)).comp (Hom.id X - p)) :
    ((A.flap p π).map g).loss (B.flap q π) ≤ (A.map f).loss B := by
  let l i := ((f.val i).image (p.image (A.val i))).leak (q.image (B.val i))
  let d i := ((f.val i).image (p.dusk (A.val i))).leak (q.dusk (B.val i))
  have : Legal l := by unfold l; legal
  have : Legal d := by unfold d; legal
  simp only [loss,map_val,flap_val]
  calc
    _ ≤ ravg (fun i => l i + d (π i)) := by
        refine lift_avg_le fun i => ?_
        rw [Hom.gate,Hom.image_sup,Hom.gate]
        apply (Sub.leak_sup_le ..).trans
        exact add_le_add (Sub.leak_mono_left (mirror (lo i) (fun h => hp.fixed h)) _)
          (Sub.leak_mono_left (mirror (hi i)
            (fun h => hp.compl.fixed (hp.dusk_le _ h))) _)
    _ = ravg (fun i => l i + d i) := spin bij l d
    _ ≤ _ := lift_avg_le fun i => Hom.leak_split_le p q (comm i) _ _

theorem act_flap (A : Swatch I X) (B : Swatch I Y)
    (hp : p.Projector) (bij : Function.Bijective π) {f : X ⟶ₕ Y}
    (comm : f.comp p = q.comp f) :
    ((A.flap p π).act f).loss (B.flap q π) ≤ (A.act f).loss B :=
  map_flap A B hp bij _ _ (fun _ => comm) (fun _ => rfl) (fun _ => rfl)

theorem flap_loss_le (A B : Swatch I X) (hp : p.Projector) (bij : Function.Bijective π) :
    (A.flap p π).loss (B.flap p π) ≤ A.loss B := by
  simpa only [act_id] using act_flap A B hp bij (q:=p) (f:=Hom.id X)
    (by rw [Hom.id_comp,Hom.comp_id])

omit [Testable I] in
theorem Soft.twice {A : Swatch I X} (s : A.Soft p) (hp : p.Projector)
    (inv : Function.Involutive π) : ((A.flap p π).flap p π).Like A := by
  have e (i) : ((A.flap p π).flap p π).val i = p.gate (A.val i) (A.val i) := by
    rw [flap_val,flap_val,flap_val,inv,Hom.gate,(hp.gate_parts ..).1,(hp.gate_parts ..).2]
    rfl
  simp only [Like,loss,e,hp.leak_gate_self,Hom.Projector.gate_self_leak]
  exact ⟨s,s⟩

theorem flap_loss {A B : Swatch I X} (a : A.Soft p) (b : B.Soft p)
    (hp : p.Projector) (inv : Function.Involutive π) :
    (A.flap p π).loss (B.flap p π) = A.loss B := by
  refine le_antisymm (flap_loss_le A B hp inv.bijective) ?_
  exact ((a.twice hp inv).loss (b.twice hp inv)).symm.trans_le
    (flap_loss_le _ _ hp inv.bijective)

theorem Soft.flip {A : Swatch I X} (s : A.Soft p) (hp : p.Projector)
    (inv : Function.Involutive π) :
    (A.flap (Hom.id X - p) π).loss ((A.flap p π).roll π) = 0 := by
  apply le_antisymm _ (loss_nonneg ..)
  unfold Soft at s
  rw [← s]
  simp only [loss,roll_val,flap_val,act_val]
  refine lift_avg_le fun i => ?_
  rw [inv]
  exact hp.gate_flip_leak ..

theorem act_flap_flip (A : Swatch I X) {B : Swatch I Y} (s : B.Soft q)
    (hp : p.Projector) (hq : q.Projector) (inv : Function.Involutive π)
    {f : X ⟶ₕ Y} (comm : f.comp p = (Hom.id Y - q).comp f) :
    ((A.flap p π).act f).loss ((B.flap q π).roll π) ≤ (A.act f).loss B := by
  apply (triangle _ (B.flap (Hom.id Y - q) π) _).trans
  rw [s.flip hq inv,add_zero]
  exact act_flap A B hp inv.bijective comm

end OAI.NumberTheory.RankCircuits.HX.Swatch
