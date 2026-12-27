module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Kite

/-!
# Changing window end

Shortening by tiny durations is an isomorphism. Markers on the
two ends are interleaved by propagation (with a tiny error), so
their windows are isomorphic over the same wire.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {α I K J : Type} {b : Budget α} [Preorder J] [Finite I] [LinearOrder I]
    {N : Net b} {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {A : Walls α K} {B : Walls α I}
    {s : Audience N}
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {t : Tier N Φ A B}
    {o : Ends I} {E : Edge b.bump.u} {W : Set I} {L : Stencil s I}
    {w : N.Fabric I} {m : Cost b I} {D : N.Weft I} {j : I}


lemma Kite.bare_short (k : Kite o W L)
    (gust : Gust b t.n E)
    (hw : Meter b w.word m)
    (surf : Surf o E D m) (hj : j ∈ o.set)
    {d : Duration b.bump} (short : d.val ≤ 10*E.ε) :
    t.Bare w m L D [iarch j d,o.cut E] := by
  have small : Small (rate₀ b) d.val :=
    ((Small.const 10).mul (E.ε_mild _)).le d.2 short
  intro i a
  have sh : (i.dur d).val ≤ 10*(i.ed E).ε := fun z => short (i.rr z)
  apply (t.echo i).spent_speed (gust.comp i.r) (hw.point i) (Slick.arch hj _ sh)
    _ (k.body hj small surf i a)
  rw [Stencil.add,Panel.cuts_append,Pt.cuts_see,List.map_cons,List.map_singleton,
    Pt.pinCut_iarch, Pt.pinCut_edge,iarch_eq]
  exact (List.sublist_append_left ..).subperm

lemma Ready.iso_roll
    {l o' : ScaleCuts b.bump I J} {ps qs : N.Ps I} {x y : N.Weft I}
    (h : Ready C B w) (t : Tier N Φ A B)
    (u : Glass L w.keys ps l) (v : Glass L w.keys qs o')
    (line : Ride R B x ps y qs)
    (mark : ∀ j, Ride R B x (l j :: ps) y (o' j :: qs))
    (wire : IsIso (t.hop w line))
    (each : ∀ j, IsIso (t.hop w (mark j)) ∧
      (h.port t (u j) x).Strong (h.port t (v j) y) (t.hop w (mark j))) :
    IsIso (h.roll t u v line mark) :=
  Window.isIso_strong _ wire (fun j => (each j).1) (fun j => (each j).2)

namespace Cruise
variable (c : Cruise C t o E W L w m)
include c

lemma shortening (hj : j ∈ o.set)
    (surf : Surf o E D m) {d : Duration b.bump}
    (short : d.val ≤ 10*E.ε) {l l' : Schedule b.bump J} (tame : l.Tame)
    (long : ∀ a, l a + d = l' a)
    (line : Ride R B D [o.cut E] D [o.cut E])
    (mark : ∀ a, Ride R B D [iarch j (l' a),o.cut E] D [iarch j (l a),o.cut E]) :
    IsIso (c.ready.roll t (c.glass hj l') (c.glass hj l) line mark) := by
  refine c.ready.iso_roll t _ _ line mark (by rw [t.stays]; infer_instance) (fun a => ?_)
  have r : Ribbon (D.down (iarch j (l a)).val) D
      [iarch j d,o.cut E] [iarch j (l' a),o.cut E] [iarch j (l a),o.cut E] :=
    (upBy_down _ _).tail (by rw [add_comm,← iarch_add,long])
  have s := surf.down hj (d:=l a) (tame a)
  exact ⟨t.last_iso r (secure_edge hj E _) c.paid.meter <|
      ((Kite.blank o).bare_short c.gust c.paid.meter s hj short).spent,
    c.ready.last_strong t r (c.drag hj _) _ _ c.paid
      (c.kite.bare_short c.gust c.paid.meter s hj short)⟩

end Cruise

/-- Error duration. -/
def chip (E : Edge b.bump.u) : Duration b.bump :=
  ⟨E.ε,E.ε_nonneg⟩

lemma chip_one (E : Edge b.bump.u) : (chip E).val ≤ 10*E.ε :=
  le_mul_of_one_le_left E.ε_nonneg (by norm_num)

lemma chip_two (E : Edge b.bump.u) : (chip E + chip E).val ≤ 10*E.ε := by
  change E.ε + E.ε ≤ _
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) E.ε_nonneg

lemma Ride.cross
    {d : Duration b.bump} (near : E.Near d.val) :
    Ride R B D [iarch o.y (d+chip E),o.cut E] D [iarch o.x d,o.cut E] := by
  refine ⟨fun i => Panel.step_of_guard ?_⟩
  rw [Pt.cuts_see, List.map_cons,List.map_singleton,List.forall_mem_cons,
    List.forall_mem_singleton]
  refine ⟨?_,Panel.guard_mem (by simp [Pt.cuts_see])⟩
  rw [i.see_cons,i.pinCut_iarch,i.pinCut_iarch]
  have q := Ends.eq_panel (i.see_edge o E)
  rw [q,iarch_eq,iarch_eq]
  exact o.guard_of_guides ((near.guides d.2).comp i.rr)

lemma Ride.back {d : Duration b.bump} (near : E.Near d.val) :
    Ride R B D [iarch o.x (d+chip E),o.cut E] D [iarch o.y d,o.cut E] := by
  rw [← o.cut_flip E]
  exact cross (o:=o.flip) near.flip

structure Schedule.Awake (l : Schedule b.bump J) (E : Edge b.bump.u) : Prop where
  tame : l.Tame
  near_plus (a) : E.Near ((l a).val+1)

namespace Schedule.Awake

variable {l : Schedule b.bump J}

lemma lower {l' : Schedule b.bump J} (h : l'.Awake E) (le : ∀ a, l a ≤ l' a) :
    l.Awake E :=
  ⟨fun a => (h.tame a).le (l a).2 (le a),
    fun a => (h.near_plus a).mono (add_le_add (le a) le_rfl)⟩

lemma delay_less {d} (h : (l.delay d).Awake E) : l.Awake E :=
  h.lower (fun _ => le_add_of_nonneg_right d.2)

lemma base (h : l.Awake E) (a) : E.Near (l a).val :=
  (h.near_plus a).mono (le_add_of_nonneg_right zero_le_one)

lemma next (h : l.Awake E) (a) : E.Near (l a+chip E).val :=
  (h.near_plus a).mono (add_le_add le_rfl (fun i => (E.ε_small i).trans (by norm_num)))

lemma twice (h : l.Awake E) (a) : E.Near (l a+chip E+chip E).val := by
  rw [add_assoc]
  refine (h.near_plus a).mono (add_le_add le_rfl (fun i => ?_))
  exact (add_le_add (E.ε_small i) (E.ε_small i)).trans (by norm_num)

end Schedule.Awake


private lemma three {U : Type*} [Category* U] {a d g h : U}
    (x : a ⟶ d) (y : d ⟶ g) (z : g ⟶ h)
    (xy : IsIso (x ≫ y)) (yz : IsIso (y ≫ z)) :
    IsIso z := by
  have epi : Epi y := epi_of_epi x _
  exact ⟨_, by rw [← cancel_epi y,← Category.assoc,IsIso.hom_inv_id_assoc,
      Category.comp_id],
    (Category.assoc _ _ _).trans (IsIso.inv_hom_id (y ≫ z))⟩

namespace Cruise

variable (c : Cruise C t o E W L w m)

lemma tack (surf : Surf o E D m) {l : Schedule b.bump J} (h : l.Awake E) :
    ∃ e : c.deck o.x_mem l D ≅ c.deck o.y_mem l D, e.hom.wire = 𝟙 _ := by
  let l₁ := l.delay (chip E)
  let l₂ := l₁.delay (chip E)
  let l₃ := l₂.delay (chip E)
  have line : Ride R B D [o.cut E] D [o.cut E] := .sub (List.Subset.refl _)
  let z : c.deck o.x_mem l₁ D ⟶ c.deck o.y_mem l D :=
    c.ready.roll t (c.glass o.x_mem l₁) (c.glass o.y_mem l) line
      (fun a => .back (h.base a))
  let y : c.deck o.y_mem l₂ D ⟶ c.deck o.x_mem l₁ D :=
    c.ready.roll t (c.glass o.y_mem l₂) (c.glass o.x_mem l₁) line
      (fun a => .cross (h.next a))
  let x : c.deck o.x_mem l₃ D ⟶ c.deck o.y_mem l₂ D :=
    c.ready.roll t (c.glass o.x_mem l₃) (c.glass o.y_mem l₂) line
      (fun a => .back (h.twice a))
  have : IsIso z := by
    apply three x y z
    · unfold x y
      rw [Ready.roll_comp]
      exact c.shortening o.x_mem surf (chip_two E) (h.tame.delay (E.ε_mild _))
        (fun _ => (add_assoc ..).symm) _ _
    · unfold y z
      rw [Ready.roll_comp]
      exact c.shortening o.y_mem surf (chip_two E) h.tame
        (fun _ => (add_assoc ..).symm) _ _

  have d (a) : Ride R B D [l₁.cuts o.x a, o.cut E] D [l.cuts o.x a, o.cut E] :=
    .snip (iarch_mono o.x (show l a ≤ l₁ a from le_add_of_nonneg_right (chip E).2))
  let f : c.deck o.x_mem l₁ D ⟶ c.deck o.x_mem l D :=
    c.ready.roll t (c.glass o.x_mem l₁) (c.glass o.x_mem l) line d
  have : IsIso f := c.shortening o.x_mem surf (chip_one E) h.tame (fun _ => rfl) _ d
  refine ⟨(asIso f).symm ≪≫ asIso z, ?_⟩
  exact Window.inv_hom_wire (asIso f)

lemma swivel (surf : Surf o E D m) {l : Schedule b.bump J} (h : l.Awake E)
    {k} (hj : j ∈ o.set) (hk : k ∈ o.set) :
    ∃ e : c.deck hj l D ≅ c.deck hk l D, e.hom.wire = 𝟙 _ := by
  rcases show j=o.x ∨ j=o.y from hj with rfl|rfl <;>
    rcases show k=o.x ∨ k=o.y from hk with rfl|rfl
  · exact ⟨.refl _,rfl⟩
  · exact c.tack surf h
  · obtain ⟨e,he⟩ := c.tack surf h
    have wire := Window.hom_inv_wire e
    rw [he,Category.id_comp] at wire
    exact ⟨e.symm,wire⟩
  · exact ⟨.refl _,rfl⟩

variable [OrderBot J]
    {x y : N.Weft I} {d : Duration b.bump} {l : Schedule b.bump J}

lemma swap
    (sx : Surf o E x m) (sy : Surf o E y m)
    {k} (hj : j ∈ o.set) (hk : k ∈ o.set)
    (a : UpBy x D (iarch j d)) (r : UpBy y D (iarch k d))
    (h : (l.delay d).Awake E) (bot : l ⊥ = 0) :
    ∃ e : c.deck hj l x ≅ c.deck hk l y,
      e.hom.wire ≫ t.hop w r.ride = t.hop w a.ride := by
  have sd : Small (rate₀ b) d.val := by
    have t := h.tame ⊥
    rwa [Schedule.delay_bot bot] at t
  have eD : x.up (iarch j d).val = D := Weft.ext (funext a)

  obtain ⟨e,he⟩ := c.swivel (D:=D) (by rw [← eD]; exact sx.up hj sd) h hj hk
  let u := c.cap hj h.delay_less.tame bot sx a
  let v := c.cap hk h.delay_less.tame bot sy r
  have wire := u.restrictIso_wire v e
  rw [he,Category.comp_id] at wire
  exact ⟨_,wire⟩

/-- Trade the duration d at j and k, identifying windows at
arbitrary ends. Compatibility after increasing along any further
common vertical path follows from the hop identity. -/
lemma trade (sx : Surf o E x m) (sy : Surf o E y m)
    {k} (hj : j ∈ o.set) (hk : k ∈ o.set)
    (a : UpBy x D (iarch j d)) (r : UpBy y D (iarch k d))
    (h : (l.delay d).Awake E) (bot : l ⊥ = 0)
    {j' k'} (hj' : j' ∈ o.set) (hk' : k' ∈ o.set) :
    ∃ e : c.deck hj' l x ≅ c.deck hk' l y,
      e.hom.wire ≫ t.hop w r.ride = t.hop w a.ride := by
  obtain ⟨e,he⟩ := c.swap sx sy hj hk a r h bot
  obtain ⟨u,hu⟩ := c.swivel sx h.delay_less hj' hj
  obtain ⟨v,hv⟩ := c.swivel sy h.delay_less hk hk'
  refine ⟨u ≪≫ e ≪≫ v,?_⟩
  change (u.hom.wire ≫ e.hom.wire ≫ v.hom.wire) ≫ _ = _
  rw [hu,hv,Category.comp_id,Category.id_comp]
  exact he

end Cruise
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net
