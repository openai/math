module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.MakeLens
public import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Flatten
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Unary
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.ShotReading
import OAI.NumberTheory.BSD.RADCOM.C10.Collage.Table
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Focus the lens

Produce the interface using arithmetic shots. Pressure, star and
price come directly from the deterministic Room query estimates
and shot readings.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Exposure
open Sheet Diag Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable [UPTheory] {W V D : Coh} [W.Here] [V.Here] [D.Here]
    {U : Ultrafilter ℕ} {J : Joint U W V} {L : Joint NW.ul V D}
    {K : Joint (NW.total U) W D}
    {ν : Coh.Limit.Flatten Prod.mk (fun _ => W) (fun _ => J) L K}
    {δ : J.Const} {o : Outer δ.toStrong L}


variable {G : QGroup} {a : ℕ} {r : Room W G a} [r.Good]
    {I : Type} [Fintype I] {P : Pins I} {c : Ctx P} {d : Desk}
    {e l m : o.g.Link} {f : r.limit.N.Arr} {y : NW → W.N.Ob}

private theorem rep (l : o.g.Link) : ∃ y, UP.RepOb y l.src :=
  let ⟨y,h,h'⟩ := UP.ob_lift l.src
  ⟨y,h,h'⟩

private theorem rep_cut (hy : UP.RepOb y l.src) {T}
    (ht : T ≤ (d.board r.limit * l.src).full) :
    ∃ u, r.RepCut d y u T := by
  have h := ((r.rep_desk d).mul hy).full
  rw [← h.eq] at ht
  obtain ⟨u,hu,f⟩ := UP.cut_lift_le h.fits ht
  exact ⟨u,.of_forall hu,f⟩

private theorem rep_term (hy : UP.RepOb y l.src) (T : Term r.limit P l.src) :
    ∃ u, r.RepCut c.toDesk y u (T.eval c) :=
  rep_cut hy ((T.eval_le c).trans (by rw [Ob.full_mul]; exact mul_le_mul' (Desk.core_le ..) le_rfl))

omit [r.Good] in
private theorem len_deliver (t : c.toDesk.Table r.limit e.src f)
    (Z : Term r.limit P (l.src * m.src)) {T} (ht : T ≤ (e.src * l.src).full) :
    len (c.deliver e (l*m) f Z ⊓ (e*l).cut T * m.tgt.full) =
      len (Z.eval c ⊓ (f * l.src.id).map T * m.src.full) := by
  have h : c.read f Z ≤ (e*(l*m)).src.full := t.read_le _
  have a : (f * (l.src * m.src).id).Mono := by wt
  change len ((e*(l*m)).cut (c.read f Z) ⊓ _ ) = _
  rw [← m.cut_full, ← Map.Link.cut_mul (e*l) m ht le_rfl, mul_assoc e,
    ← Map.Link.cut_inf, Map.Link.len_cut _ (inf_le_left.trans h),
    ← a.len_map (inf_le_left.trans (by simpa [t.on.src] using h)), a.map_inf, t.map_read,
    Ob.id_mul, ← mul_assoc, Arr.map_mul_id _ le_rfl]
  simpa [t.on.src] using ht

private theorem push_limit {q B S} (h : Shot ν o r c.toDesk q e f B S) (hy : UP.RepOb y l.src)
    {ι : Type} [Fintype ι] (p : Pens ι (Term r.limit P l.src)) {us : ι → NW → W.N.Cut}
    (hu : ∀ k, r.RepCut c.toDesk y (us k) ((p.tgt k).eval c))
    {T} (ht : T ≤ (e.src * l.src).full)
    {v} (hv : r.RepCut c.toDesk y v ((f * l.src.id).map T)) (w t : ℝ) :
    Tendsto (fun ij =>
      (r.zDeg c.toDesk q ij (y ij.1)).P
        ((Room.realPens p.w us ij.1).push w (W.νη.cut (v ij.1))) t)
      (NW.total U)
      (𝓝 ((D.D (B * (o.realize l).tgt)).P
        ((p.map (c.deliver e l f)).push w ((e*l).cut T)) t)) := by
  let a : ι ⊕ Unit → r.limit.N.Cut :=
    Sum.elim (fun k => (p.tgt k).eval c) (fun _ => (f * l.src.id).map T)
  let ws : ι ⊕ Unit → ℝ := Sum.elim p.w (fun _ => w)
  let vs : ι ⊕ Unit → NW → W.N.Cut := Sum.elim us (fun _ => v)
  have va : ∀ k, r.RepCut c.toDesk y (vs k) (a k)
    | .inl i => hu i
    | .inr _ => hv
  have p₁ i : (Room.realPens p.w us i).push w (W.νη.cut (v i)) = Room.realPens ws vs i :=
    Pens.ext rfl (funext fun k => by cases k <;> rfl)
  have p₂ : (p.map (c.deliver e l f)).push w ((e*l).cut T) =
      ⟨ws, fun k => readout e l f (a k)⟩ := by
    refine Pens.ext rfl (funext fun k => ?_)
    cases k with
    | inl => rfl
    | inr =>
      have hm : (f * l.src.id).Mono := h.table.mono.mul (by wt)
      exact congrArg (e*l).cut (hm.comap_map (by simpa [h.table.on.src] using ht)).symm
  simp_rw [p₁,p₂]
  exact h.limit hy ws va t

variable [FreeUl U] [r.Seq]

private theorem lens [BareTheory.{0}] [δ.toStrong.Here] [Shifted L] [r.Φ.Optimal]
    (N : Rig δ.toStrong L r.Φ)
    (ν : Coh.Limit.Flatten Prod.mk (fun _ => W) (fun _ => J) L K) :
    Nonempty (Lens (s := r.limit) (Φ := o.g) o.realize N) := by
  refine ⟨{
    Shot := Shot ν o r
    fee := fee r
    exterior := {
      nl := o.nl_realize
      base := o.base_realize
      graph := o.graph_realize
      zero := o.same (o.nl_realize _) .zero (by rw [o.link_realize, o.link_zero])
      one := o.same (o.nl_realize _) .one (by rw [o.link_realize, o.link_one])
      plus := fun y z => o.same (o.nl_realize _) ((o.nl_realize y).plus (o.nl_realize z))
        (by rw [o.link_realize, o.link_plus, o.link_realize, o.link_realize])
      mul := fun y z => o.same (o.nl_realize _) ((o.nl_realize y).mul (o.nl_realize z))
        (by rw [o.link_realize, o.link_mul, o.link_realize, o.link_realize]) }
    out := fun y X => by rw [o.wit_iff (o.nl_realize _), o.link_realize]; rfl
    table := Shot.table
    form := Shot.form
    neutral := Shot.neutral
    pack_tgt := Shot.pack_tgt
    unary := unary ν o N
    retag := fun w _ _ _ _ _ a => Shot.retag w a
    mul := fun w _ _ _ _ _ _ _ _ _ a b => Shot.mul w a b
    pressure := ?_
    price := ?_
    star := ?_ }⟩
  · intro I I' _ _ P P' u X c q e f B S l x h hc hx hq he hz ι _ p hp t
    obtain ⟨y,hy⟩ := rep l
    choose us hu using fun k => rep_term (c := c.restrict u) hy (p.tgt k)
    rw [← h.table.len_core]
    exact tendsto_nhds_unique (h.limit hy p.w hu t)
      (r.zPressure U hx hc hq he hz hy.fits hy.eq hp t hu)
  · intro I I' _ _ P P' u X c q e f B S l x h hh hc hx hq he hz T g hg
    obtain ⟨y,hy⟩ := rep l
    obtain ⟨_,_,hu,-,hv,cl,dd⟩ := r.zWitness U hx hc hq he hz hy.fits hy.eq hh hg
    rw [← h.table.len_core]
    exact h.lift hy hh hu cl hv dd
  · intro I _ P l ι _ x a p w t hp ha hw ht
    obtain ⟨Y,Z,hY,k⟩ := r.zStar x ha hp hw ht
    obtain ⟨m,rfl⟩ : ∃ m : o.g.Link, m.src = Y := ⟨o.g.link Y,by simp⟩
    refine ⟨m,Z,hY,?_⟩
    intro X c q e f B S h hc hx hq hs he T hT
    obtain ⟨y,hy⟩ := rep l
    choose us hu using fun k => rep_term (c := c) hy (p.tgt k)
    have hon := h.table.on
    obtain ⟨v,hv⟩ := rep_cut (d := c.toDesk) hy (T := (f * l.src.id).map T) (by wt)
    have t₁ := push_limit h hy p hu hT hv w t
    have t₂ := push_limit h hy p hu bot_le (v := fun _ => ⊥)
      ⟨.of_forall fun _ => bot_le, by rw [Arr.map_bot]; exact UP.cut_bot ..⟩ w t
    simp_rw [Map.Link.cut_bot, W.νη.cut_bot] at t₂
    rw [len_deliver h.table Z hT]
    refine tendsto_nhds_unique (t₁.sub t₂) (k U hx hc he hq ?_ hy.fits hy.eq hu hv)
    intro i n j
    rw [Cfg.probe_apply]
    rcases hs i with b|⟨z,b⟩ <;> simp [b]

end OAI.NumberTheory.BSD.RADCOM.C10.Exposure

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Diag

public theorem makeLens [QueryService] [Coh.Limit.FlattenTheory.{0,0,0}] [BareTheory.{0}] :
    MakeLens where
  make := by
    intro _ W V D _ _ _ _ U _ J _ δ _ G hG a r _ _ _ L _ o N
    have := QueryService.seq hG r
    obtain ⟨K,⟨ν⟩⟩ := Coh.Limit.FlattenTheory.exists_flatten fubiniOn.inj_prod
      (fun _ => W) (fun _ => J) L
    exact Exposure.lens N ν

end OAI.NumberTheory.BSD.RADCOM.C10
