module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Jet


@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake

open _root_.CategoryTheory CategoryTheory SharedCat P2 BSD.Bound

namespace Jet

variable {C : Context} {W : WX C}
  {P : Type*} [Category.{0} P] [Preadditive P]
  (p : W.Paint P)
  {v w : W.α → Wrd W.I} {ps qs : List (Cut W.T)}
  (r : QSlot.Restr (W.trunk v) ps qs)
  (d : W.T) (j : ∀ i, WOp (v i) (w i))
  (a b : W.T)

/-- Chart arrow from the payload. -/
def trip :
    (p.slot v ps).obj a ⟶ (p.slot w qs).obj b :=
  (p.push (operate W r d j (b-a))).app a b (gap W a b)


lemma trip_eq :
    trip p r d j a b =
      (QSlot.res _ _ _ (p.restrict r)).app a ≫
        (p.push ((W.realize qs d j).advance (b-a))).app a b (gap W a b) := by
  rw [trip,operate,push_prepend,Sat.prepend_app]

lemma trip_congr {d d' : W.T} {j j' : ∀ i, WOp (v i) (w i)}
    (e : d = d') (f : j = j') :
    trip p r d j a b = trip p r d' j' a b := by
  rw [e,f]

end Jet


namespace Perf

variable {C : Context} {T : Theme} {I J : Type}
  {v : I → ℝ} {u : J → ℝ}
  {o : Voice} {X : Perf C T v u}

namespace Player

variable (D : X.Player o)
  {K : Finset ℝ} (q : K ⊆ T.posLists) (s : K ⊆ o.axes T)
  (d : Form) {i j : Faces K}
  {F : List (Edge ℝ)} {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K)

attribute [local irreducible] LegTwist.instPartialOrder

include q in
private lemma seat (fr : Forest F) :
    (X.W o).station.Slot (X.cuts _ F) (X.mark (atAxis s hx)) :=
  X.solid _ (X.valid_word o ((Line.single q s).v hx)) fr


/-- `trip` payload with no phase. -/
@[instance_reducible]
def liftOff (h : i ≤ j) (a b : (X.W o).T) :=
  Jet.trip D.paint (X.holes_restr q s h)
    (X.jetPrice o (peg s i) (peg s j))
    (X.jet o (peg s i) (peg s j)) a b


private lemma hover (fr : Forest F) (e : x = y)
    (p : x < y → T.scene.Covers F [(x,y)]) :
    let a := X.pitch ((Line.single q s).v hx) d
    let b := X.pitch ((Line.single q s).v hy) d
    (D.glide (Line.single q s) hx hy e.le p).app a b (X.pitch_add_bias ..).le =
      (D.paint.push (X.fly o (atAxis s hx) (atAxis s hy) (X.cuts _ F) (b-a))).app a b
        (Jet.gap (X.W o) a b) := by
  subst y
  intro a b
  rw [glide_self, Sat.relax_app]
  suffices ∀ (g : (X.W o).T), g = 0 → ∀ p q,
      (Sat.id _).app a b p =
        (D.paint.push (X.fly o (atAxis s hx) (atAxis s hx) (X.cuts _ F) g)).app a b q
    from this (b-a) (sub_self _) _ _
  rintro _ rfl p q'
  rw [X.fly_self _ _ (seat q s hx fr), D.paint.push_id]


lemma liftOff_same (f : i ⟶ j) (e : apex i = apex j) :
    (D.charts (Line.single q s) d).map f =
      D.liftOff q s f.le (X.pitch ((Line.single q s).tip i) d)
        (X.pitch ((Line.single q s).tip j) d) := by
  rw [charts_map,face,Sat.prepend_app,liftOff,Jet.trip_eq]
  exact _ ≫= upper
where
  upper := hover D q s d (apex_in i) (apex_in j) (forest_rays j) e
    (cover_ray (f.le (apex_mem i)))


private lemma liftOff_fly (fr : Forest F)
    (h : x < y) (mem : (x,y) ∈ F) (p : T.scene.Covers F [(x,y)]) (g) :
    (X.strikeOn o ((Line.single q s).run hx hy h) p).advance g =
      X.fly o (atAxis s hx) (atAxis s hy) (X.cuts _ F) g := by
  let r := (Line.single q s).run hx hy h
  have inc : X.cuts (o.axes T) [(x,y)] ⊆ X.cuts _ F :=
    List.map_subset _ (fun _ a => List.mem_singleton.mp a ▸ mem)
  rw [fly,jetSat,X.jetPrice_live o r.live,X.jet_live o r.live]
  apply congrArg (Sat.advance · _)
  rw [strikeOn,X.strike_pos]
  exact (X.W o).descend_realize (X.has_sail _ _) (seat q s hx fr) (seat q s hy fr) inc


variable {cap cap' : (X.W o).Cap}

private lemma zoom (fr : Forest F)
    (h : x < y) (l : Live (o.axes T) (x,y))
    (mem : (x,y) ∈ F)
    (p : x < y → T.scene.Covers F [(x,y)])
    (pay : X.Pays (x,y) cap cap')
    (a b c : (X.W o).T)
    (e : X.stride o l cap cap' = b - a)
    (k : b + X.fuel o l ≤ c) (ok) :
    (D.glide (Line.single q s) hx hy h.le p).app a c ok =
      (D.paint.push (X.fly o (atAxis s hx) (atAxis s hy) (X.cuts _ F) (b-a))).app a b
        (Jet.gap (X.W o) a b) ≫
      (D.phaseOn ((Line.single q s).v hy) l (p h)).app b c k := by
  rw [glide_lt (t := h), Sat.relax_app]
  have z := D.hop_agrees ((Line.single q s).run hx hy h) (p h) fr pay
  rw [e,hop,liftOff_fly q s hx hy fr h mem] at z
  rw [← Sat.comp_app]
  · exact z.symm ..
  · rw [← add_assoc,add_sub_cancel]
    exact k


/-- Intermediate height `b`: static for the trip to `b`,
then phase paid to ordinary target pitch. -/
lemma liftOff_strict (f : i ⟶ j) (l : Live (o.axes T) (apex i,apex j))
    (p : T.scene.Covers (rays j) [(apex i,apex j)])
    (pay : X.Pays (apex i,apex j) cap cap')
    (b : (X.W o).T)
    (e : X.stride o l cap cap' = b - X.pitch ((Line.single q s).tip i) d)
    (k : b + X.fuel o l ≤ X.pitch ((Line.single q s).tip j) d) :
    (D.charts (Line.single q s) d).map f =
      D.liftOff q s f.le (X.pitch ((Line.single q s).tip i) d) b ≫
        (D.phaseOn ((Line.single q s).tip j) l p).app _ _ k := by
  rw [charts_map,face,Sat.prepend_app,liftOff,Jet.trip_eq,Category.assoc]
  have mem : (apex i,apex j) ∈ rays j :=
    mem_rays.mpr ⟨mem_fringe.mpr ⟨f.le (apex_mem i),l.lt⟩,rfl⟩
  exact _ ≫= zoom D q s (apex_in i) (apex_in j) (forest_rays j) l.lt l mem
    (fun _ => p) pay _ _ _ e k _

end Player
end Perf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake
