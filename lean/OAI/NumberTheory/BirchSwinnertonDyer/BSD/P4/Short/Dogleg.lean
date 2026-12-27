module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Crossing


@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short

open _root_.CategoryTheory CategoryTheory

variable {C : Type*} [Category* C] {s : Scene C}
    {A X B A' X' B' : C}

def Via (p : Lens s A) (x : Lens s X) (q : Lens s B) (f : A ⟶ B) : Prop :=
  ∃ u v, p.Reads x u ∧ x.Reads q v ∧ u ≫ v = f

variable {p : Lens s A} {x : Lens s X} {q : Lens s B} {f : A ⟶ B}
    {p' : Lens s A'} {x' : Lens s X'} {q' : Lens s B'} {f' : A' ⟶ B'}

lemma Via.move (h : Via p x q f)
    {i : A' ≅ A} {j : B' ≅ B} (hi : p'.Both p i) (hj : q'.Both q j)
    (eq : Across i j f' f) :
    Via p' x q' f' := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_,hi.hom.comp hu,hv.comp hj.inv, by rw [Category.assoc,
    ← Category.assoc u,eq.hom_assoc,j.hom_inv_id,Category.comp_id]⟩

lemma Via.change (h : Via p x q f) {i : X' ≅ X} (hi : x'.Both x i) :
    Via p x' q f :=
  let ⟨_,_,hu,hv,r⟩ := h
  ⟨_,_, hu.comp hi.inv, hi.hom.comp hv, by simpa using r⟩

end BSD.P4.Short

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log Plus
variable {α I K : Type} [Fintype I] [LinearOrder I] {b : Budget α}
    {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {t : Tier N Φ T B} {c : Cabin M B Y A D}
    {x : I} {m : Cost b I} {p : N.Ferry} {w : N.Fabric I}
    {e : Amount b} {E : Edge b.bump.u}


/-! Chase the two trades through a common upper cap. -/

lemma twoTrades
    {d d' z z' f f' : N.Weft I} {ps : N.Ps I}
    (l : Ride R B d ps z ps) (r : Ride R B f ps z ps)
    (l' : Ride R B d' ps z' ps) (r' : Ride R B f' ps z' ps)
    (up : Ride R B z ps z' ps)
    (mono : Mono (t.hop w r'))
    {i : t.station w d ps ≅ t.station w f ps}
    {j : t.station w d' ps ≅ t.station w f' ps}
    (hi : i.hom ≫ t.hop w r = t.hop w l)
    (hj : j.hom ≫ t.hop w r' = t.hop w l')
    (a : Ride R B d ps d' ps) (a' : Ride R B f ps f' ps) :
    Across i j (t.hop w a) (t.hop w a') := by
  constructor
  rw [← cancel_mono (t.hop w r'),Category.assoc,Category.assoc,hj,t.hops,t.hops,
    ← t.hops w r up, ← Category.assoc, hi,t.hops]

variable {ps : N.Ps I} {r v : Reading s w.keys ps}
    (h : Ready C B w)

lemma Ready.awry
    (eq : ∀ i a, (r.atPt i a).shield.cuts ⊆ (v.atPt i a).shield.cuts)
    (d) :
    (h.look t r d).Reads (h.look t v d) (𝟙 _) := by
  rw [← t.stays w (.sub (List.Subset.refl _))]
  exact (h.reads _ (fun i a => .sub (eq i a))).lens t

lemma Ready.swing
    (eq : ∀ i a, List.Perm (r.atPt i a).shield.cuts (v.atPt i a).shield.cuts)
    (d) :
    (h.look t r d).Both (h.look t v d) (.refl _) :=
  ⟨h.awry (fun i a => (eq i a).subset) d, h.awry (fun i a => (eq i a).symm.subset) d⟩

variable {o : Ends I} {d d' : N.Weft I}

omit [Fintype I] [LinearOrder I] in
lemma UpBy.weft_up
    [Fintype I] [LinearOrder I] {b : Budget α} {N : Net b} {d d' : N.Weft I}
    {p} (h : UpBy d d' p) : d.up p.val = d' := Weft.ext (funext h)

omit [Fintype I] [LinearOrder I] in
lemma UpBy.weft_down
    [Fintype I] [LinearOrder I] {b : Budget α} {N : Net b} {d d' : N.Weft I}
    {p} (h : UpBy d d' p) : d'.down p.val = d :=
  Weft.ext (funext fun i => sub_eq_iff_eq_add.mpr (h i).symm)

abbrev Strand (s : Audience N) (C : Catalog R M n) (t : Tier N Φ T B)
    (c : Cabin M B Y A D) x :=
  Harbor C t c x ∅ (.blank s _) (.blank s _)

namespace Strand
variable (g : Strand s C t c x w m p e E)
include g


variable (X : Focus s)

lemma still :
    (X.mark x).Fits w.keys [] := (X.nil x).mono (g.keys.trans (Set.empty_subset _))

lemma here :
    (X.mark x).Fits (p.withAt x w).keys [] :=
  (X.nil x).mono (g.keys_active.trans (Set.union_empty _).subset)

lemma there (X : Duration b.bump) :
    ((Focus.fixed s X).mark (old x)).Fits (p.withNew w).keys [(ends x).cut E] := by
  intro i a
  exact (g.starboard.glass (ends x).x_mem (through X) ⊤ i a).perm (.swap ..)

abbrev left (d) := g.base.port t (g.here X) d

abbrev right (X : Duration b.bump) (z) := g.starboard.ready.port g.next (g.there X) z


lemma glow {X : Duration b.bump} {d z}
    (i : g.shore (through X) d ≅ g.deck (through X) z) :
    (g.left (Focus.fixed s X) d).Both (g.right X z) (Window.wireIso i) := by
  have k := g.base.window_wire t (g.glass (through X)) g.starboard.ready _
    (g.starboard.glass (ends x).x_mem _) i ⊤
  have k' : (g.left (Focus.fixed s X) d).Both
      (g.starboard.ready.eye g.next (g.starboard.glass (ends x).x_mem (through X)) z ⊤)
      (Window.wireIso i) := k
  have r : (g.starboard.ready.eye g.next (g.starboard.glass (ends x).x_mem (through X)) z ⊤).Both
      (g.right X z) (.refl _) :=
    g.starboard.ready.swing (fun _ _ => .swap ..) z
  simpa using k'.trans r

end Strand


structure Dogleg (g : Strand s C t c x w m p e E)
    (d m' d' : N.Weft I)
    (δ X : Duration b.bump) : Prop where
  first : UpBy d m' (iarch x δ)
  second : UpBy m' d' (iarch x δ)
  begin_ : Entry E x d (extra m x e)
  middle : Entry E x m' (extra m x e)
  ending : Entry E x d' (extra m x e)
  small : Small (rate₀ b) δ.val
  short : Small (rate₀ b) X.val
  near : E.Near (X.val + δ.val + 1)

namespace Dogleg

variable {g : Strand s C t c x w m p e E}
    {u : N.Weft I}
    {δ X : Duration b.bump}
    (k : Dogleg g d u d' δ X)

abbrev low (_k : Dogleg g d u d' δ X) := u.hang (E.w - δ.val)
abbrev high (_k : Dogleg g d u d' δ X) := u.hang (E.w + δ.val)

omit [Fintype I] [LinearOrder I] in
private abbrev cabinWithStrand (_k : Dogleg g d u d' δ X) :
    {c' : Cabin M B Y A D // Strand s C t c' x w m p e E} := ⟨c, g⟩

include k

omit [Fintype I] [LinearOrder I] k in
lemma ascend
    [Fintype I] [LinearOrder I] {b : Budget α}
    {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {t : Tier N Φ T B} {c : Cabin M B Y A D}
    {x : I} {m : Cost b I} {p : N.Ferry} {w : N.Fabric I}
    {e : Amount b} {E : Edge b.bump.u}
    {d d' : N.Weft I}
    {g : Strand s C t c x w m p e E}
    {u : N.Weft I}
    {δ X : Duration b.bump}
    (k : Dogleg g d u d' δ X) (i) : d i ≤ d' i :=
  (k.first.le i).trans (k.second.le i)

lemma early : UpBy k.low (u.hang E.w) (iarch new δ) :=
  .spare u (sub_add_cancel ..)

lemma late : UpBy (u.hang E.w) k.high (iarch new δ) :=
  .spare u rfl

lemma leap (i) : k.low i ≤ k.high i :=
  (k.early.le i).trans (k.late.le i)

lemma below :
    Surf (ends x) E k.low (append m e) :=
  k.early.weft_down ▸ (g.sail k.middle).down (ends x).y_mem k.small

lemma above :
    Surf (ends x) E k.high (append m e) :=
  k.late.weft_up ▸ (g.sail k.middle).up (ends x).y_mem k.small


/-- Carry a readable factorization on the edge-side leap back
to the active shift. -/
lemma via {V} {v : Lens (scene Φ T s) V}
    (h : Via (g.right X k.low) v (g.right X k.high)
      (g.next.hop _ (.inc k.leap))) :
    Via (g.left (Focus.fixed s X) d) v (g.left (Focus.fixed s X) d')
      (t.hop _ (.inc k.ascend)) := by
  have x₀ := (ends x).x_mem
  have y₀ := (ends x).y_mem
  have awake := awake_through k.small k.short k.near
  have tame := awake.delay_less.tame
  have l := k.first.hang E.w
  have r := k.second.hang (E.w + δ.val)
  obtain ⟨i,hi⟩ := g.starboard.trade (g.sail k.begin_) k.below
    x₀ y₀ l k.early awake rfl x₀ x₀
  obtain ⟨j,hj⟩ := g.starboard.trade (g.sail k.ending) k.above
    y₀ x₀ (.spare d' rfl) r awake rfl x₀ x₀
  apply h.move (g.glow (g.launch _ tame k.begin_ ≪≫ i)) (g.glow (g.launch _ tame k.ending ≪≫ j))
  have up (t) := (k.late.le t).trans (r.le t)
  have a (t) := (l.le t).trans ((k.second.hang E.w).le t)
  exact (g.across _ k.ascend (.inc a) tame k.begin_ k.ending).trans
    (twoTrades (i:=Window.wireIso i) (j:=Window.wireIso j) _ _ _ _ (.inc up)
      (r.cut.mono _ _ (secure_edge x₀ E _)) hi hj _ _)


omit [Fintype I] [LinearOrder I] k in
lemma budget
    [Fintype I] [LinearOrder I] {b : Budget α}
    {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {t : Tier N Φ T B} {c : Cabin M B Y A D}
    {x : I} {m : Cost b I} {p : N.Ferry} {w : N.Fabric I}
    {e : Amount b} {E : Edge b.bump.u}
    {d d' : N.Weft I}
    {g : Strand s C t c x w m p e E}
    {u : N.Weft I}
    {δ X : Duration b.bump}
    (k : Dogleg g d u d' δ X) (y) : m y ≤ extra m x e y := by
  by_cases h : y = x
  · subst y
    rw [extra_here]
    exact le_add_of_nonneg_left k.cabinWithStrand.property.rate.nonneg
  · rw [extra_away _ _ h]

lemma room (i) :
    Room i.v ∅ (u i) (i.profile m) :=
  (k.middle i).space.mono fun y _ j => k.budget y (i.rr j)

abbrev spot (_k : Dogleg g d u d' δ X) : Focus s := .fixed s X

omit [Fintype I] [LinearOrder I] k in
lemma boot
    [Fintype I] [LinearOrder I] {b : Budget α}
    {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {t : Tier N Φ T B} {c : Cabin M B Y A D}
    {x : I} {m : Cost b I} {p : N.Ferry} {w : N.Fabric I}
    {e : Amount b} {E : Edge b.bump.u}
    {d d' : N.Weft I}
    {g : Strand s C t c x w m p e E}
    {u : N.Weft I}
    {δ X : Duration b.bump}
    (k : Dogleg g d u d' δ X) : Germ.Boot C b.bump Y p.word :=
  p.boot C k.cabinWithStrand.val.allowsY

abbrev cove := Net.cove c p k.boot g.ready u (E.w + δ.val)

lemma canopy :
    k.cove.Canopy (k.spot.mark x) (k.spot.mark (old x)) := by
  refine ⟨g.still _,fun L =>
    (k.spot.duo (old_ne_new x) L).mono (p.withNew_keys_le (g.keys.trans (Set.empty_subset _))),
    fun _ _ => .iold .nil _ _,?_⟩
  refine g.ready.full (g.ready.fever g.paid (k.spot.nil x) (fun i _ => ?_))
  exact (((Hot.nil.mpr (k.room i)).enlarge (Set.empty_subset _)).pin (d:=i.dur X)
    (Set.mem_singleton _) (i.amt_small k.short))


end Dogleg

/-!
# Padding

Suppose the return extends off S at T−pad. Divide there by the pad,
extend, and multiply by the pad afterwards.
-/

namespace Lane
open SharedCat

variable {X : Focus s} {S : Cut (OTb b.bump I)}
    {H L r : Duration b.bump} {lo hi hi' z : N.Weft I}
    (l : Lane o S H L r lo hi z X)
    (h : Ready C B w)
    (keys : w.keys ⊆ o.set)

include l keys

lemma outbound :
    (h.scope t (l.leave keys) hi').Reads (h.port t (l.enter keys) hi') (t.tap w hi' [S]) := by
  apply (h.reads _ _).lens
  intro i a
  apply Panel.step_of_guard
  intro _ hp
  rcases hp with _ | ⟨_,hp⟩
  · exact l.snag.guard i a
  · exact Panel.guard_mem (.tail _ hp)

lemma swizzle (he : l.Opens h t keys)
    {lo' : N.Weft I}
    (incr : ∀ i, lo i ≤ lo' i)
    (left : IsIso (t.hop w (ps:=[S]) (.inc incr)))
    (hl : (h.port t (l.enter keys) lo).Strong (h.port t (l.enter keys) lo') (t.hop w (.inc incr)))
    (right : ∀ i, hi i ≤ hi' i) (climb : ∀ i, lo' i ≤ hi' i) :
    Via (h.port t (l.enter keys) lo') (h.scope t (l.leave keys) hi')
      (h.port t (l.enter keys) hi') (t.hop w (.inc climb)) := by
  obtain ⟨f,eq,_,hf⟩ := he
  have g : (h.scope t (l.leave keys) hi).Reads (h.scope t (l.leave keys) hi') (t.hop w (.inc right)) :=
    (h.reflects _ _ _ _ _ (.inc right)).lens t
  have u := (hl.both (e:=asIso (t.hop w (.inc incr)))).inv.comp (hf.comp g)
  refine ⟨_,_,u,l.outbound h keys,?_⟩
  rw [asIso_inv,Category.assoc,Category.assoc,t.hops,
    ← t.hops w (.sub (List.nil_subset [S])) (.inc right),
    ← Category.assoc f,eq,t.hops,
    ← t.hops w (.inc incr) (.inc climb),
    IsIso.inv_hom_id_assoc]

end Lane


namespace Dogleg
variable {g : Strand s C t c x w m p e E}
    {u : N.Weft I}
    {δ X : Duration b.bump}
    (k : Dogleg g d u d' δ X)
    {a : Amount b} (Z : E.Pad a)

abbrev lower := k.low.down ((ends x).pad Z).val
abbrev upper := k.high.down ((ends x).pad Z).val

lemma below' (small : Small (rate₀ b) a) :
    Surf (ends x) E (k.lower Z) (append m e) :=
  k.below.down_pad (by simp [low,Weft.hang_val]) Z small

lemma above' (small : Small (rate₀ b) a) :
    Surf (ends x) E (k.upper Z) (append m e) :=
  k.above.down_pad (by simp [high,Weft.hang_val]) Z small

omit [Fintype I] [LinearOrder I] in
lemma pinned
    [Fintype I] [LinearOrder I] {b : Budget α}
    {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {t : Tier N Φ T B} {c : Cabin M B Y A D}
    {x : I} {m : Cost b I} {p : N.Ferry} {w : N.Fabric I}
    {e : Amount b} {E : Edge b.bump.u}
    {d d' : N.Weft I}
    {g : Strand s C t c x w m p e E}
    {u : N.Weft I}
    {δ X : Duration b.bump}
    (k : Dogleg g d u d' δ X) : w.keys ⊆ {x} :=
  k.cabinWithStrand.property.keys.trans (Set.empty_subset _)

lemma shift {H} (h : H = δ + δ) :
    UpBy (k.lower Z) (k.upper Z) (iarch new H) := by
  have j : UpBy k.low k.high (iarch new H) :=
    .spare u (by rw [h]; change _ + (_ + _) = _; abel)
  intro i
  change _ - _ + _ = _ - _
  rw [← j]; abel


variable {L : Duration b.bump}

abbrev outside (L) :=
  k.canopy.lens E.fits t (p.pane k.boot s (Cove.Height (E.w+δ.val)) L)

def Solved (L : Duration b.bump) : Prop :=
  Via (g.left k.spot d) (k.outside L) (g.left k.spot d')
    (t.hop _ (.inc k.ascend))

theorem solved (small : Small (rate₀ b) a)
    {H r} {z : N.Weft (Plus I)}
    (l : Lane (ends x) ((ends x).cut E) H L r (k.lower Z) (k.upper Z) z k.spot)
    (h : l.Opens g.starboard.ready g.next (p.withNew_keys_le k.pinned)) :
    k.Solved L := by
  obtain ⟨iso,strong⟩ := g.starboard.ready.pad _ g.starboard.gust g.starboard.paid
    (k.below' Z small) k.below Z (upBy_down _ _) (l.enter (p.withNew_keys_le k.pinned)) l.tidy
  apply k.via
  exact (l.swizzle _ _ h (upBy_down _ _).le iso strong (upBy_down _ _).le k.leap).change
    (k.canopy.pane L)

end Dogleg
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
