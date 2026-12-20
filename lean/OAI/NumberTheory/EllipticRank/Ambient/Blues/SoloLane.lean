module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Chorister
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Wheelhouse

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater
namespace Run
variable (z : Run)

open Filter
variable [PrismAPI] [z.toPlayhouse.OffBook]
namespace Bench
variable {z} (b : z.Bench)

/-- Internal bypass of selected lane. -/
@[internal] def bypass (i : z.Pod) (g : z.Via b.R z.Sock) (j : z.Pod) : z.Via b.R z.String :=
  ★[f := (z.spool (z.stepIn j)).comp g](if j = i then 0 else f)

omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma side_off (i : z.Pod) (g : z.Via b.R z.Sock)
    (mute : ∀ j, j ≠ i → z.C.act (z.spool (z.stepIn j)) (z.C.act g b.a) = 0) :
    ∀ᶠ d in b.rows, ∀ j, j ≠ i → b.Off d ((z.spool (z.stepIn j)).comp g) := by
  have := z.pod_small z.v
  have e j (hne : j ≠ i) : b.bypass i g j = (z.spool (z.stepIn j)).comp g := by
    standardize with hne; exact ite_eq_right hne
  have off := b.off_all (b.bypass i g) (by unfold bypass; legal) fun j => by
    by_cases ne : j = i
    · rw [ne,show b.bypass i g i = 0 by standardize; exact ite_eq_left rfl]
      exact HX.act_zero_map _
    · rw [e j ne, ZeroCue,HX.act_comp,mute _ ne]
  exact off.mono (fun _ h j ne => by rw [←e j ne]; exact h j)

set_option maxHeartbeats 300000 in
lemma solo_wash {k g} (pr : z.Projects b.x (z.lot k) g)
    {f : Advert z.toPlayhouse} (stamp : f.Print k) (i : z.Pod)
    {d} (l : b.Late d) (side : ∀ j, j ≠ i → b.Off d ((z.spool (z.stepIn j)).comp g)) :
    b.wash d f.s (b.dye (z.push.comp g) -
      b.belt (f.A i) (b.dye ((z.spool (z.stepIn i)).comp g))) := by
  have r := b.carries l
  have c := z.curtain
  bstd with side pr stamp r c
  exact F.paints_one pr stamp c r i fun j ne => F.dye_clean (side j ne) _

lemma solo_lane {k g} (pr : z.Projects b.x (z.lot k) g)
    {f : Advert z.toPlayhouse} (stamp : f.Print k) (fit : f.Fit) (i : z.Pod)
    (mute : ∀ j, j ≠ i → z.C.act (z.spool (z.stepIn j)) (z.C.act g b.a) = 0) :
    b.echo f.s (z.C.act z.push (z.C.act g b.a)) =
      b.tint f.s (f.A i) (b.echo f.s (z.C.act (z.spool (z.stepIn i)) (z.C.act g b.a))) := by
  have read a := b.echo_spec f.s (b.mild (b.short_spool pr stamp (fit.nominal a)))
  rw [←HX.act_comp, ←HX.act_comp, show z.push = z.spool z.there from rfl,
    read z.there, read (z.stepIn i), tint_paint, paint_eq, soaked_iff]
  filter_upwards [b.late,b.side_off i g mute] with d l side
  exact b.solo_wash pr stamp i l side

end Bench

/-- On single-supported inputs the cart cable implies a playback stripe
 for that lane alone. Even though there can be hyper-many other inputs, we get them
 all washed simultaneously by demanding tuple vanishing (`side_off`). -/
lemma cart_playback (sale : z.NilSale)
    {c : Quote} {f : z.cfg.Cart} (hc : z.cfg.Client c) (hf : z.cfg.Filled c f)
    {p : z.C.Pin ⊤ _} (m : p ∈ₕ z.cartzone c f)
    (i : Quota) (mute : ∀ j, j ≠ i → p.fst.eval j = 0) :
    ∀ᶠ b : z.Bench in atTop, b.echo c.s p.snd =
      b.tint c.s (f i) (b.echo c.s (p.fst.eval i)) := by
  obtain ⟨a,h,rfl⟩ := Zone.mem_image.mp m
  have read j : (z.C.act z.wheel a).fst.eval j = z.C.act (z.spool (z.stepIn (z.seat j))) a := by
    rw [wheel,HX.act_pair,Pin.fst_pair,Pin.eval_act_tuple]
  simp only [read] at mute ⊢
  simp only [wheel,HX.act_pair,Pin.snd_pair]
  filter_upwards [Bench.lot h] with b q
  obtain ⟨g,pr,rfl⟩ := q
  rw [←z.cart_s c f]
  simpa only [Playhouse.cart_A,Playhouse.ticket_seat] using
    b.solo_lane pr (z.cart_print sale hc hf) (z.cart_fit hc hf) (z.seat i)
      (fun j ne => by
        rw [←z.seat_ticket j]; apply mute
        exact fun e => ne (by rw [←e,Playhouse.seat_ticket]))
