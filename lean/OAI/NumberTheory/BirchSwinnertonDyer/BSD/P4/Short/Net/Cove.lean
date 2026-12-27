module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Peek
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Berth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Wind

/-!
# Landing on a unary window

The joint global window on the new axis: use the unary
window externally. Pass a reel; or read via the wire model.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log Plus
variable {α I K : Type} [Fintype I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {m : α × ℕ → ℕ} {s : Audience N} {w : N.Fabric I} {p : N.Ferry}

/-- Setup: unary on spare, active twist d. -/
structure Cove (c : Cabin M B Y A D) (p : N.Ferry)
    (a : Germ.Boot C b.bump Y p.word) (h : Ready C A w)
    (_d : N.Weft I) (_u : Amount b) where
  ready : Ready C D (p.withNew w)
  splice : Splice c.foyer (p.armedReady a) h ready

variable {c : Cabin M B Y A D} {a : Germ.Boot C b.bump Y p.word} {h : Ready C A w}
    {d : N.Weft I} {u : Amount b}

def cove (c : Cabin M B Y A D) (p : N.Ferry)
    (a : Germ.Boot C b.bump Y p.word) (h : Ready C A w) (d) (u) :
    Cove c p a h d u :=
  ⟨p.ready_withNew h c.allowsD, Splice.outer c.foyer _ _ _⟩

namespace Cove
variable (g : Cove c p a h d u) (hm : Many.Fits b.bump m)

abbrev Height (u : Amount b) := iheft () u

abbrev Tie (d : N.Weft I) (u : Amount b) ps qs :=
  Fuse (.fixed (Height u)) ps d [] (d.hang u) qs

lemma tie (d : N.Weft I) (u : Amount b) : Tie d u [] [] := by
  unfold Tie Height
  rw [iheft_eq]
  exact Berth.empty d

lemma tiePin (d : N.Weft I) (u : Amount b) (L) : Tie d u [iarch () L] [iarch new L] :=
  ⟨N.secure_one _,N.secure_nil,N.secure_one _,(tie d u).degree,.inew .nil _⟩


variable (t : Tier N Φ T B)
variable {ps ps' : N.Ps Unit} {qs qs' : N.Ps (Plus I)}

abbrev ext (_g : Cove c p a h d u) (hm : Many.Fits b.bump m) (t : Tier N Φ T B) :=
  lamp hm ⋙ c.tensor.right (w.cell R A d []) ⋙ t.send

lemma fuzzy {X Y' : N.Gallery R Y} {f f' : X ⟶ Y'} (l : Fuzzy Φ f f') :
    (g.ext hm t).map f = (g.ext hm t).map f' :=
  ((l.left (base Y) (flock N R _ hm)).right c.out (w.cell R A d [])).send t

def spring (f : Tie d u ps qs) :
    (g.ext hm t).obj (p.fabric.fixed R Y (Height u) ps) ≅
      (c.next hm t).station (p.withNew w) (d.hang u) qs :=
  t.send.mapIso (c.zipper hm g.splice f)

lemma across (f : Tie d u ps qs) (f' : Tie d u ps' qs')
    (l : Ride R Y (.fixed (Height u)) ps (.fixed (Height u)) ps')
    (r : Ride R D (d.hang u) qs (d.hang u) qs') :
    Across (g.spring hm t f) (g.spring hm t f')
      ((g.ext hm t).map (p.fabric.ride l))
      ((c.next hm t).hop (p.withNew w) r) := by
  have j := c.zipper_across hm g.splice f f' l (.sub (List.nil_subset _)) r
  simp only [Fabric.ride,Ride.arrow_id] at j
  exact j.map t.send

abbrev berth := g.spring hm t (tie d u)
abbrev land (L) := g.spring hm t (tiePin d u L)


abbrev read (_g : Cove c p a h d u) (hm : Many.Fits b.bump m) (t : Tier N Φ T B) (L) :=
  (c.next hm t).tap (p.withNew w) (d.hang u) [iarch new L]

lemma read_across (L) :
    Across (g.berth hm t) (g.land hm t L)
      ((g.ext hm t).map (p.read R Y (Height u) L))
      (g.read hm t L) :=
  g.across hm t _ _ (.openCut _) (.openCut _)

variable {P : Stencil s I} {Q : Stencil s (Plus I)}

structure Canopy (_g : Cove c p a h d u) (P : Stencil s I) (Q : Stencil s (Plus I)) : Prop where
  active : P.Fits w.keys []
  mark (L : Duration b.bump) : Q.Fits (p.withNew w).keys [iarch new L]
  same (i a) : Seamless [] (P.panel i a).cuts (Q.panel i a).cuts
  full : (h.mural active.read d).Full

namespace Canopy

variable {g hm t} (k : g.Canopy P Q)

abbrev lens (k : g.Canopy P Q)
    (hm : Many.Fits b.bump m) (t : Tier N Φ T B)
    {X : N.Gallery R Y} (r : Mural s X) :
    Lens (scene Φ T s) ((g.ext hm t).obj X) :=
  ((r.lamp hm).times c.out (h.mural k.active.read d)).lens t

lemma reads {X Y' : N.Gallery R Y} {r : Mural s X} {v : Mural s Y'}
    {f} (hf : r.Reads v f) :
    (k.lens hm t r).Reads (k.lens hm t v) ((g.ext hm t).map f) :=
  (((Mural.flock hm).reads_id.times (base Y) hf).times c.out
    (h.mural k.active.read d).reads_id).lens t

lemma reads_id {X : N.Gallery R Y} {r v : Mural s X}
    (hf : r.Reads v (𝟙 X)) :
    (k.lens hm t r).Reads (k.lens hm t v) (𝟙 _) := by
  rw [← (g.ext hm t).map_id]
  exact k.reads hf

lemma pin (L) :
    (k.lens hm t (p.pinMural a s (Height u) L)).Both
      (g.ready.port (c.next hm t) (k.mark L) (d.hang u))
      (g.land hm t L) :=
  (c.zipper_bright hm g.splice (tiePin d u L)
    (p.full_pinMural a s (Height u) L) k.full (r:=(k.mark L).read)
    (fun i j => (k.same i j).inew (i.dur L))).lens t

lemma pane (L) :
    (k.lens hm t (p.pane a s (Height u) L)).Both
      (g.ready.scope (c.next hm t) (k.mark L) (d.hang u))
      (g.berth hm t) :=
  (c.zipper_bright hm g.splice (tie d u)
    (p.full_pane a s (Height u) L) k.full (r:=(k.mark L).wire)
    (fun i j => (k.same i j).inew (i.dur L))).lens t

variable {r L H : Duration b.bump} (z : Germ.Cert a p.baton (Height u) r L H)

lemma wire :
    (k.lens hm t (p.wireMural a z s)).Both
      (k.lens hm t (p.pane a s (Height u) L)) (.refl _) := by
  have f := (p.pane_clear a s (Height u) L).reads.comp (p.reel_reads a z s)
  rw [p.reel_ret] at f
  exact ⟨k.reads_id (p.wire_pane a z s z.ml), k.reads_id f⟩

lemma peeks {X Y' : N.Gallery R Y} {r : Mural s X} {v : Mural s Y'}
    {f} (hf : r.Peeks Φ v f) :
    (k.lens hm t r).Reads (k.lens hm t v) ((g.ext hm t).map f) :=
  ((hf.left (base Y) (Mural.flock_full hm)).right c.out k.full).lens t

lemma recover {r L H : Duration b.bump} (z : Germ.SeedTicket Φ a p.baton (Height u) r L H) :
    (k.lens hm t (p.pinMural a s (Height u) L)).Reads
      (k.lens hm t (p.pane a s (Height u) H))
      ((g.ext hm t).map (p.recover a z)) := by
  have l := k.reads_id (hm:=hm) (t:=t)
    (p.frost_pin a s (Height u) L).symm.clear.reads
  have m := k.peeks (hm:=hm) (t:=t) (p.recover_peeks s a z)
  have r := k.reads_id (hm:=hm) (t:=t)
    (p.frost_pane a s (Height u) H).clear.reads
  simpa only [Category.id_comp,Category.comp_id] using! (l.comp m).comp r

end Canopy
end Cove
end BSD.P4.Short.Net

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log Plus

variable {α I K : Type} [Fintype I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {m : α × ℕ → ℕ} {s : Audience N} {w : N.Fabric I} {p : N.Ferry}
    {c : Cabin M B Y A D}
    {a : Germ.Boot C b.bump Y p.word} {h : Ready C A w}
    {d : N.Weft I} {u : Amount b} {r L : Duration b.bump}


namespace Cove

variable (g : Cove c p a h d u) (hm : Many.Fits b.bump m) (t : Tier N Φ T B)
    (z : Germ.SeedTicket Φ a p.baton (Height u) r L (L+r))

abbrev snip (_g : Cove c p a h d u) (hm : Many.Fits b.bump m)
    (t : Tier N Φ T B) (l : r ≤ L) :=
  (c.next hm t).hop (p.withNew w) (x:=d.hang u) (ps:=[iarch new L]) (.snip (iarch_mono _ l))

def haul :
    (c.next hm t).station (p.withNew w) (d.hang u) [iarch new L] ⟶
      (c.next hm t).station (p.withNew w) (d.hang u) [] :=
  (g.land hm t L).inv ≫ (g.ext hm t).map (p.recover a z) ≫ (g.berth hm t).hom

lemma haul_across :
    Across (g.land hm t L) (g.berth hm t) ((g.ext hm t).map (p.recover a z))
      (g.haul hm t z) :=
  .carry ..

lemma haul_ret : g.read hm t L ≫ g.haul hm t z = 𝟙 _ :=
  ((g.read_across hm t L).comp (g.haul_across hm t z)).eq
    (Across.id _) (by rw [← Functor.map_comp,g.fuzzy hm t (p.recover_ret a z),(g.ext hm t).map_id])

lemma haul_short : g.haul hm t z ≫ g.read hm t r = g.snip hm t z.sm :=
  ((g.haul_across hm t z).comp (g.read_across hm t r)).eq
    (g.across hm t _ _ (.snip (iarch_mono _ z.sm)) (.snip (iarch_mono _ z.sm)))
    (by rw [← Functor.map_comp,g.fuzzy hm t (p.recover_short a z)]; rfl)

variable {P : Stencil s I} {Q : Stencil s (Plus I)}

lemma bright (k : g.Canopy P Q) :
    (g.ready.port (c.next hm t) (k.mark L) (d.hang u)).Reads
      (g.ready.scope (c.next hm t) (k.mark (L+r)) (d.hang u)) (g.haul hm t z) :=
  (k.pin L).inv.comp ((k.recover z).comp (k.pane (L+r)).hom)

include z in
lemma spools (k : g.Canopy P Q)
    (i : Glass Q (p.withNew w).keys [] ((through (L+r)).cuts new)) :
    Spools (g.ready.window (c.next hm t) i (d.hang u)) := by
  refine ⟨z.sm,⟨g.haul hm t z, g.haul_ret hm t z, g.haul_short hm t z,?_⟩⟩
  have f := (g.bright hm t z k).comp
    (g.ready.look_eye (c.next hm t) i (d.hang u) ⊤).inv
  rwa [Iso.refl_inv,Category.comp_id] at f

end Cove
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
