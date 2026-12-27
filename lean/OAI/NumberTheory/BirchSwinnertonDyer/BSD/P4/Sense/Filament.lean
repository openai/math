module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Thick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Stain

/-!
# Lifting through leg grading

To compare cleared coordinates in a flow tower, we need to pass
to the leg slices. Here we prove a criterion to do that.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose]
public section
noncomputable section

namespace BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable (T : Sense R p J) (U : Sense R p K)
variable {x : Wrd I} {y : Wrd J} {z : Wrd K}
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}

abbrev wick (x : Wrd I) := (S.sky x).wick (S.isPMat x)
abbrev sliceWick (x : Wrd I) (l) := (S.sliceSky x l).wick (S.slice_isPMat x l)
abbrev scalarWick := S.scalar.wick S.scalar_pMat

open QSlot

omit [Finite I] [LinearOrder I] in
theorem twist_rays :
    (TMap.ofHom LegTwist.twistHom).Rays (STw.rays p I) (SBase.rays p I) :=
  fun i x y => ⟨i,x,y,rfl,rfl⟩

variable {S} {l : I → Leg}

section
variable {X : Sh I (SBase p I) (Obj S.P)}
variable {Y : Sh I (STw p I) (Obj S.P)}

structure Filament (l) (f : Pt X → Pt Y) : Prop where
  haunt (v) : (f v).deg = LegTwist.slice l v.deg
  le {v w} : f v ≤ f w ↔ v ≤ w
  surj (v) : v.deg.leg = l → ∃ w, f w = v

namespace Filament
omit [LinearOrder I] [LinearOrder K]
variable {f : Pt X → Pt Y}


theorem flow (h : Filament l f) : Pt.Flow (SBase.rays p I) S.rays f :=
  ⟨fun _ _ => h.le.mpr, _, STw.slice_rays _ _, h.haunt⟩

theorem inj (h : Filament l f) : Function.Injective f :=
  fun _ _ e => le_antisymm (h.le.mp e.le) (h.le.mp e.ge)

variable {U}

theorem reflect (h : Filament l f)
    {Z : Sh K (SBase p K) (Obj U.P)} {g : Pt Z → Pt X}
    (a : Pt.Flow (SBase.rays p K) S.rays (f ∘ g)) :
    Pt.Flow (SBase.rays p K) (SBase.rays p I) g := by
  obtain ⟨τ,r,d⟩ := a.follows
  refine ⟨fun _ _ k => h.le.mp (a.mono k), _, r.trans twist_rays, fun v => ?_⟩
  exact congrArg LegTwist.twist ((h.haunt _).symm.trans (d v))

theorem iso {X' : Sh I (SBase p I) (Obj S.P)} (h : Filament l f) (e : X' ≅ X) :
    Filament l (f ∘ Pt.ap e.hom) := by
  refine ⟨fun _ => h.haunt _, fun {v w} => ?_, fun v hv => ?_⟩
  · rw [Function.comp_apply, Function.comp_apply, h.le]
    exact ⟨fun p => by simpa [← Pt.ap_comp] using Pt.ap_mono e.inv p,
      fun p => Pt.ap_mono _ p⟩
  · obtain ⟨w,rfl⟩ := h.surj v hv
    exact ⟨w.ap e.inv, by simp [← Pt.ap_comp]⟩

def tilt (v : Pt (LegTwist.onLeg Y l)) : Pt Y :=
  ⟨⟨v.deg,l⟩,v.val⟩

theorem standard (Y : Sh I (STw p I) (Obj S.P)) (l) :
    Filament l (tilt (Y := Y) (l := l)) := by
  refine ⟨fun _ => rfl, fun {_ _} =>
    ⟨fun ⟨h,p⟩ => ⟨h.1,p⟩, fun ⟨h,p⟩ => ⟨⟨h,le_rfl⟩,p⟩⟩, ?_⟩
  rintro ⟨⟨d,k⟩,v⟩ e
  cases e
  exact ⟨⟨d,v⟩,rfl⟩

end Filament
end

open Filament
variable (S x l) (i : I) (a : S.per.A)

theorem duct_tilt {ps qs}
    (e : ps.map (LegTwist.slice l).cut = qs)
    (lp : Live (S.slice x l) [S.unet.c i] ps)
    (lq : Live (S.X x) [S.net.c i] qs) :
    ∃ f, Filament l f ∧
      Duct (SBase.rays p I) S.rays S.tiltPt f ∧
      ∀ v, f ((S.sliceWick x l i a).act lp v) = (S.wick x i a).act lq (f v) := by
  subst qs
  let g := reindex (S.X x) ps (LegTwist.slice l)
  have fg := (standard _ _).iso g
  refine ⟨_, fg, ⟨fg.flow, fun v => ?_⟩, fun v => ?_⟩
  · rw [Function.comp_apply, ← Pt.ap_comp]
    unfold g
    erw [π_reindex_hom]
    rfl
  · rw [Function.comp_apply, Wick.act, ← Pt.ap_comp]
    erw [TowerEnd.pull_hom (LegTwist.slice l) (ps := [S.unet.c i]) ((S.sky x).op i a) lq,
      Pt.ap_comp]
    rfl

theorem level_tilt (n) :
    ∃ f, Filament l f ∧ Duct (SBase.rays p I) S.rays S.tiltPt f ∧
      ∀ v, f ((S.sliceWick x l i a).run n v) = (S.wick x i a).run n (f v) :=
  S.duct_tilt x l i a (map_level ..) _ _

theorem glow_tilt :
    Glow (S.sliceWick x l i a) (S.wick x i a) S.tiltPt :=
  fun n => (S.level_tilt x l i a n).imp fun _ => And.right

variable {S U x l i a} {m : K → Leg} {j : K} {b : U.per.A}

theorem glow_of_tilt {f : Pt (S.X x) → Pt (U.X z)}
    (w : Wired (S.wick x i a) (U.wick z j b) f)
    (h : ∀ l, Glow (S.sliceWick x l i a) (U.wick z j b) (f ∘ S.tiltPt)) :
    Glow (S.wick x i a) (U.wick z j b) f := by
  intro n
  obtain ⟨g,d⟩ := w n
  refine ⟨g,d,fun v => ?_⟩
  let l := v.deg.leg
  obtain ⟨k,fk,dk,hk⟩ := S.level_tilt x l i a n
  obtain ⟨u,e⟩ := fk.surj v rfl
  rw [← e, ← hk]
  exact (h l).run (dk.trans d) u

theorem wired_of_tilt {f : Pt (S.slice x l) → Pt (U.slice z m)}
    (w : Wired (S.sliceWick x l i a) (U.wick z j b) (U.tiltPt ∘ f)) :
    Wired (S.sliceWick x l i a) (U.sliceWick z m j b) f := by
  intro n
  obtain ⟨g,d⟩ := w n
  obtain ⟨k,fk,dk,_⟩ := U.level_tilt z m j b n
  choose p hp using fun v => fk.surj (g v) (by rw [d.deg]; rfl)
  have flow := d.toFlow
  rw [← show k ∘ p = g from funext hp] at flow
  exact ⟨p, fk.reflect flow, fun v => fk.inj (by rw [hp, d.commute, dk.commute]; rfl)⟩

/-- Verify glow from the scalar coordinate readings. -/
theorem glow_stain {f : Pt (S.slice x l) → Pt (U.X z)}
    (w : Wired (S.sliceWick x l i a) (U.wick z j b) f)
    (leg : ∀ v, (f v).deg.leg = m) {k : K → ℕ}
    (pass : ∀ v, U.Pass z (f v).deg k)
    (h : ∀ c, ∃ g, Glow (S.sliceWick x l i a) (U.scalarWick j b) g ∧
      ∀ v, U.Stain (f v) k c (g v)) :
    Glow (S.sliceWick x l i a) (U.wick z j b) f := by
  have hk := pass ⟨0,0⟩
  rw [Pass, leg] at hk
  choose r e using fun v => (standard _ m).surj (f v) (leg v)
  have e' : U.tiltPt ∘ r = f := funext e
  rw [← e'] at w h ⊢
  suffices Glow (S.sliceWick x l i a) (U.sliceWick z m j b) r from
    this.trans (U.glow_tilt _ _ _ _)
  refine (U.fixed z m).glow (hx' := U.scalar_pMat) hk (wired_of_tilt w) ?_
  intro c
  obtain ⟨g,hg,p⟩ := h c
  have : ((U.fixed z m).out k hk c).pt ∘ r = g :=
    funext fun v => (p v).eq
  rw [this]
  exact hg

variable (i a)

theorem glow_fixed {k} (hk : (S.grid x l).Clears k) (c) :
    Glow (S.sliceWick x l i a) (S.scalarWick i a) ((S.fixed x l).out k hk c).pt :=
  ((S.fixed x l).respects_out k hk c).glow _ _ _ _

variable {e : I ↪ K} {ρ : S.per.A → U.per.A}
open Limits

section

variable {F : Obj S.P ⥤ Obj U.P} [Vec.Push F] [Vec.SpanPush F]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {τ : TMap (SBase p I) (SBase p K)} {σ : TMap (STw p I) (STw p K)}
variable {θ : x.ι ≃ z.ι} {A : Txn F τ S.mat U.mat}
variable {G : Txn F σ (S.X x) (U.X z)}

theorem Stamp.towerRel (r : S.Stamp U e θ A G) (lamp : Lamp S.scalar U.scalar e ρ A)
    (rays : σ.Rays S.rays U.rays) (rays' : τ.Rays (SBase.rays p I) (SBase.rays p K))
    (cuts : ∀ i, σ.cut (S.net.c i) = U.net.c (e i))
    (leg : ∀ l, ∃ m, ∀ v : Pt (S.slice x l), (G.pt (S.tiltPt v)).deg.leg = m) :
    G.TowerRel ((S.sky x).op i a) ((U.sky z).op (e i) (ρ a)) := by
  have w : Wired (S.wick x i a) (U.wick z (e i) (ρ a)) G.pt :=
    wired_txn rays (descends_level (S.sky x) (U.sky z) (S.isPMat _) (U.isPMat _) rays cuts G i)
  refine Glow.towerRel rays (glow_of_tilt w fun l => ?_)
  obtain ⟨k,hk⟩ := (S.grid x l).clear
  obtain ⟨m,hm⟩ := leg l
  refine glow_stain (k := carry e k) ((S.glow_tilt _ _ _ _).wired.trans w) hm
    (fun v => (r (d := (S.tiltPt v).deg) hk).choose) fun c => ?_
  obtain ⟨c,rfl⟩ := θ.surjective c
  exact ⟨_, (glow_fixed i a hk c).trans (lamp.glow rays' S.scalar_pMat U.scalar_pMat i a),
    fun v => r.stain ⟨hk,rfl⟩⟩

end

variable {T} {f : J ↪ K}

section
variable {μ : BiAdd (Obj S.P) (Obj T.P) (Obj U.P)} [Vec.Prod μ] [Vec.SpanProd μ]
variable {τ : TMap₂ (SBase p I) (SBase p J) (SBase p K)}
variable {σ : TMap₂ (STw p I) (STw p J) (STw p K)}
variable {θ : x.ι × y.ι ≃ z.ι} {A : Stack μ τ S.mat T.mat U.mat}
variable {G : Stack μ σ (S.X x) (T.X y) (U.X z)}

def Beam (e : I ↪ K) (ρ : S.per.A → U.per.A)
    (G : Stack μ σ (S.X x) (T.X y) (U.X z)) : Prop :=
  ∀ ⦃ps qs us⦄, Regular (S.X x) ps → Regular (T.X y) qs → Regular (U.X z) us →
    ∀ {D}, G.NatRel D (π _ _) (π _ _) (π _ _) →
    ∀ i a lp lu, D.NatRel D
      (TowerEnd.slot ps lp ((S.sky x).op i a)) (𝟙 (QSlot _ qs))
      (TowerEnd.slot us lu ((U.sky z).op (e i) (ρ a)))

theorem Stamp₂.beam (r : S.Stamp₂ T U e f θ A G) (lamp : Lamp₂ S.scalar U.scalar e ρ A)
    (rr : ∀ y, (σ.right y).Rays S.rays U.rays)
    (rl : ∀ x, (σ.left x).Rays T.rays U.rays)
    (rr' : ∀ y, (τ.right y).Rays (SBase.rays p I) (SBase.rays p K))
    (desc : ∀ i (n : ℕ), G.Descends [n • S.net.c i] [] [n • U.net.c (e i)])
    (leg : ∀ l v', ∃ m, ∀ v : Pt (S.slice x l), (G.pt (S.tiltPt v) v').deg.leg = m) :
    Beam e ρ G := by
  intro ps qs us hp hq hu D d i a lp lu
  refine natRel_stack (x := S.wick x i a) (z := U.wick z (e i) (ρ a))
    rr rl (fun v' => ?_) (T.isPMat _) hp hq hu d lp lu
  have w : Wired (S.wick x i a) (U.wick z (e i) (ρ a)) (G.pt · v') :=
    wired_stack (x := S.wick x i a) (z := U.wick z (e i) (ρ a)) rr (desc i) v'
  refine glow_of_tilt w (fun l => ?_)
  obtain ⟨k,hk⟩ := (S.grid x l).clear
  obtain ⟨k',hk',_⟩ := T.pass_above y v'.deg 0
  obtain ⟨m,hm⟩ := leg l v'
  refine glow_stain (k := carry e k + carry f k') ((S.glow_tilt _ _ _ _).wired.trans w) hm
    (fun v => (r (d := (S.tiltPt v).deg) hk hk').choose) fun c => ?_
  obtain ⟨⟨c,c'⟩,rfl⟩ := θ.surjective c
  refine ⟨_, (glow_fixed i a hk c).trans
    (lamp.glow rr' S.scalar_pMat U.scalar_pMat i a (T.stainPt v' hk' c')),
    fun v => ?_⟩
  have h : S.Stain (S.tiltPt v) k c (((S.fixed x l).out k hk c).pt v) := ⟨hk,rfl⟩
  have h' : T.Stain v' k' c' (T.stainPt v' hk' c') := ⟨hk',rfl⟩
  exact r.stain h h'

end

variable (S)

theorem grow_sky_impl (e : I ↪ J) (h : S.B.Sub e B) (x : Wrd I) (i a) :
    (S.grow e h x).TowerRel ((S.sky x).op i a)
      (((S.withB B).sky (x.reaxis e)).op (e i) a) :=
  Stamp.towerRel (S := S) (U := S.withB B) (e := e) (ρ := id) i a (S.stamp_grow h x)
    (S.lamp_grow _ h) (LegTwist.inflateTMap_rays _ _ _)
    (Twist.inflateMap_rays _ _ _) (fun i => Subtype.ext (S.carry_net B e i))
    (fun l => ⟨carry e l, fun _ => rfl⟩)

theorem red_sky_impl {n} (h : n ≤ S.n) (x : Wrd I) (i a) :
    (S.red h x).TowerRel ((S.sky x).op i a)
      (((S.withN n).sky x).op i (S.reduceA h a)) :=
  Stamp.towerRel (e := .refl I) (ρ := S.reduceA h) i a (S.stamp_red h x) (S.lamp_red h) (.id _) (.id _)
    (fun _ => rfl) (fun l => ⟨l, fun _ => rfl⟩)

variable (e f) (h : S.B.Sub e C) (g : B.Sub f C) (hd : Disjoint S.B.s B.s)
variable {θ : x.ι × y.ι ≃ z.ι}
variable {G : Stack (S.tensor h g hd).day (LegTwist.joinMap S.ref e f)
  (S.X x) ((S.withB B).X y) ((S.withB C).X z)}

theorem beams
    (r : S.Stamp₂ (S.withB B) (S.withB C) e f θ (S.matStack e f h g hd) G) :
    Beam e id G ∧ Beam f id G.flip := by
  have rr : ∀ y, ((LegTwist.joinMap S.ref e f).right y).Rays S.rays (S.withB C).rays :=
    LegTwist.joinMap_right_rays _ _ _ _
  have rl : ∀ x, ((LegTwist.joinMap S.ref e f).left x).Rays (S.withB B).rays (S.withB C).rays :=
    LegTwist.joinMap_left_rays _ _ _ _
  constructor
  · exact r.beam (S.lamp_stack_left _ _ h g hd) rr rl (Twist.joinMap_right_rays _ _ _ _)
      (descends_day_left (S.sky x) ((S.withB C).sky z) rl rr (S.isPMat _)
        ((S.withB B).isPMat _) ((S.withB C).isPMat _) G
        (fun i => Subtype.ext (S.carry_net C e i)))
      (fun l v' => ⟨carry e l + carry f v'.deg.leg, fun _ => rfl⟩)
  · exact Stamp₂.beam r.flip (S.lamp_stack_right _ _ h g hd) rl rr
      (Twist.joinMap_left_rays _ _ _ _)
      (descends_day_right ((S.withB C).sky z) rl rr (S.isPMat _)
        ((S.withB B).isPMat _) ((S.withB C).isPMat _) G ((S.withB B).sky y)
        (fun i => Subtype.ext ((S.withB B).carry_net C f i)))
      (fun l v' => ⟨carry e v'.deg.leg + carry f l, fun _ => rfl⟩)

theorem beams_stack (x y) :
    Beam e id (S.stack e f h g hd x y) ∧ Beam f id (S.stack e f h g hd x y).flip :=
  S.beams _ _ _ _ _ (S.stamp_stack h g hd x y)

theorem beams_square :
    Beam e id (S.square e f h g hd) ∧ Beam f id (S.square e f h g hd).flip :=
  S.beams _ _ _ _ _ (S.stamp_square h g hd)

end BSD.P4.Sense

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
