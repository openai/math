module

public import OAI.NumberTheory.EllipticRank.IPC.Spectate
public import OAI.NumberTheory.EllipticRank.LEX.Thaw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {a : D.Box} {x : D.Ticket}

lemma Ticket.Fresh.ht (R : D.Ready) (h : x.Fresh) : x.loc.ht ≤ toll x.slot := by
  obtain ⟨s,z,rfl⟩ := h
  change z.root.ht ≤ _
  rw [z.ht, slot_ticket, toll_supply]
  exact R.cost s

lemma Ticket.Fresh.leak (R : D.Ready) (h : x.Fresh) (τ : E.Trace) :
    τ.May (tap x.sig) (tap D.y.sym (-1) + tap x.loc.sym) D.leak := by
  obtain ⟨s,z,rfl⟩ := h
  change τ.May (tap (D.buy s z).sig) _ _
  rw [buy_same]
  exact (R.issue_leak s z τ).up (Test.add_le.mpr
    ⟨(z.from_root _).trans Test.snd_le,Test.fst_le⟩)

lemma Supply.leak (R : D.Ready) {r} (h : Supply r a) (τ : E.Trace) :
    τ.May (tray a) (tap D.y.sym (-1) + rootsTest (sites a) 0) (a.card * D.leak) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact .sum (fun _ m => ((h.fresh _ m).leak R τ).up
    (add_le_add le_rfl (root_in (site m) _)))

namespace Stage

variable {S T : D.Stage}

def stress (S : D.Stage) : Exact E.Ω := tap D.y.sym (-1) + tray S.box

lemma Safe.stress (g : S.Safe) : S.τ.Good S.stress :=
  g.good.transfer (.blind (by simp [Stage.stress,foot])) (.blind (by simp [Stage.stress,foot]))

lemma Safe.stress_plus (R : D.Ready) (g : S.Safe) (h : Supply S.τ.roots a) :
    (S.plus a).τ.p (S.plus a).stress ≤ S.τ.p S.stress + a.card * D.leak := by
  have j := good_roots (Expedition.sites a) 0
  have b := (g.stress.enlarge j h.dis).bid
  have eq := g.stress.spectate j h.dis
  rw [rootsTest_stamp] at eq
  rw [eq] at b
  have c := b.use (h.leak R _) (add_le_add Test.fst_le le_rfl)
  refine (c.down ?_).cold (g.plus R h).stress
  rw [Stage.stress, box_plus, tray_union (g.dis h), ← add_assoc]
  exact add_le_add Test.fst_le le_rfl

lemma spent_plus (R : D.Ready) (h : Supply S.τ.roots a) :
    D.spent (S.plus a).τ ≤ D.spent S.τ + ∑ x ∈ a, toll x.slot := by
  unfold spent
  rw [τ_plus, roots_enlarge, Finset.sum_union h.dis]
  simp only [earned_enlarge]
  rw [add_sub_right_comm]
  unfold sites
  rw [Finset.sum_image h.inj]
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ m => (h.fresh _ m).ht R)

lemma Safe.slide_opens (R : D.Ready) (g : S.Safe) (o : S.Opens T) (m : x ∈ S.box) (t) :
    T.τ.p (T.slide x t) = S.τ.p (S.slide x t) := by
  obtain ⟨a,h,rfl⟩ := o
  unfold Stage.slide
  have d := g.dis h
  rw [base_shift S d (d.mono_left (Finset.singleton_subset_iff.mpr m)), add_right_comm]
  exact h.p R (g.slide m _) ((S.y_base _).trans Test.fst_le)

lemma Linear.opens (R : D.Ready) (g : S.Safe) (o : S.Opens T)
    (m : x ∈ S.box) (l : S.Linear x) : T.Linear x := by
  intro t ht
  rw [g.slide_opens R o m]
  exact l t ht

lemma Safe.linear_plus_single (R : D.Ready) (g : S.Safe)
    (h : Supply S.τ.roots {x}) : (S.plus {x}).Linear x := by
  obtain ⟨s,z,rfl⟩ := h.fresh x (by simp)
  let y := (D.buy s z).ticket
  have u : z.root ∉ S.τ.roots := by
    simpa [Ticket.loc, Tag.ticket, buy] using h.dis
  intro t ht
  have b := (z.add_good g.good u t).bid
  have zero : S.τ.p S.foot = 0 := by simpa using g.good.zero
  rw [z.add_p g.good u t,zero,zero_add,R.rate] at b
  have c := b.use (R.issue_price s z t _)
    (Test.add_le.mpr ⟨Test.snd_le,S.y_foot.trans Test.fst_le⟩)
  have m : y ∈ (S.plus {y}).box := by simp [box_plus]
  have v := (g.plus R h).slide m t
  rw [τ_plus, sites_singleton] at v ⊢
  refine ((c.down ?_).cold v).trans ?_
  · have e : (S.plus {y}).base {y} = S.foot := by
      simpa using S.base_put (a := ∅) (g.dis h)
    rw [Stage.slide,e]
    exact add_le_add Test.fst_le (buy_same s z t).le
  · rw [slot_ticket,wrate_supply,werr_supply]
    have d : 0 ≤ P.s.dust := by unfold Scale.dust Scale.H; positivity
    exact add_le_add le_rfl (mul_le_of_le_one_left d ht)

lemma Safe.linear_fresh (R : D.Ready) (g : S.Safe)
    (h : Supply S.τ.roots a) (m : x ∈ a) : (S.plus a).Linear x :=
  have sub := Finset.singleton_subset_iff.mpr m
  (g.linear_plus_single R (h.sub sub)).opens R (g.plus R (h.sub sub))
    (S.opens_sub h sub) (by simp [box_plus])

def burner (S : D.Stage) (f : E.Seat D.machine.fuel) : Exact E.Ω := S.foot + tap f.sym

variable {f : E.Seat D.machine.fuel}

lemma Safe.burn (g : S.Safe) (m : f.root ∉ S.τ.roots) : (S.Fueled f).Good (S.burner f) :=
  f.add_good g.good m _

lemma burner_stamp (S : D.Stage) (f) : (S.burner f).stamp 0 = S.burner f := by simp [burner]

lemma Safe.burn_opens (R : D.Ready) (g : S.Safe) (o : S.Opens T) (m : f.root ∉ T.τ.roots)
    {F : Type} {p : E.Ω → F} (l : (S.Fueled f).Live (S.burner f) p) :
    (T.Fueled f).H (T.burner f) p = (S.Fueled f).H (S.burner f) p := by
  obtain ⟨a,h,rfl⟩ := o
  rw [τ_plus, mem_roots_enlarge, not_or] at m
  have j : Supply (S.Fueled f).roots a := h.at_roots (by simp [Fueled,roots_enlarge,h.dis,m.2])
  unfold Fueled burner
  rw [τ_plus,enlarge_comm,S.foot_shift (g.dis h), add_right_comm]
  exact j.H R (g.burn m.1) (S.y_foot.trans Test.fst_le) l

lemma burn_live {α : Shape P.g} {x y : E.Ω → α.Label} (R : D.Ready)
    (ty : D.machine.Typed α y) (lx : S.τ.Live S.foot x) (ly : S.τ.Live S.foot y) :
    (S.Fueled f).Live (S.burner f) (x - D.machine.T f α y) :=
  Live.map₂ (Live.enlarge_left lx _ _)
    ((R.works.known f α y ty _).trans (.add (Live.enlarge_left ly _ _) (.le Test.snd_le)))
    (· - ·)

lemma Safe.type {t : P.Port} {y : D.Tag (.key t)} (g : S.Safe) (m : y.ticket ∈ S.box) :
    D.machine.Typed t.shape y.sig := g.typed _ m

variable {t : P.Port} {u v : D.Tag (.key t)}

lemma Safe.burn_ticket (R : D.Ready) (g : S.Safe)
    (mu : u.ticket ∈ S.box) (mv : v.ticket ∈ S.box) :
    (S.Fueled f).Live (S.burner f) (u.sig - D.machine.T f _ v.sig) :=
  burn_live R (g.type mv) (.le (S.in_foot mu)) (.le (S.in_foot mv))

lemma Absorbs.opens (R : D.Ready) (g : S.Safe) (o : S.Opens T)
    (mu : u.ticket ∈ S.box) (mv : v.ticket ∈ S.box) (h : S.Absorbs u v) :
    T.Absorbs u v :=
  fun _ m => (g.burn_opens R o m (g.burn_ticket R mu mv)).le.trans
    (h _ (fun e => m (o.roots e)))

private lemma absorb_at (R : D.Ready) (k : P.C.Key) (x z : E.Seat (D.raw (.key k))) (f)
    (n : [D.y,x.root,z.root,f.root].Nodup)
    (s := ({D.y,x.root,z.root,f.root} : Finset E.Root)) (hs : s = {D.y,x.root,z.root,f.root} := by rfl)
    (p := D.issue (.key k) x - D.machine.T f _ (D.issue (.key k) z))
    (hp : p = D.issue (.key k) x - D.machine.T f _ (D.issue (.key k) z) := by rfl) :
    (start s).Live (rootsTest s 0) p ∧
    (start s).H (rootsTest s 0) p ≤ P.rate (.key k) + P.s.dust := by
  let A := tap D.y.sym + tap x.sym + tap z.sym + tap f.sym
  have l : (start s).Live A p := by
    rw [hp]
    refine Live.map₂ ?_ ?_ (fun a b : (P.C.shape k).Label => a - b)
    · exact (R.issue_live _ _ _).up
        ((Test.add_le.mpr ⟨Test.snd_le, Test.fst_le⟩).trans (Test.fst_le.trans Test.fst_le))
    · refine (R.works.known f _ _ (R.issue_typed k z) _).trans (.add ?_ (.le Test.snd_le))
      exact (R.issue_live _ _ _).up
        ((Test.add_le.mpr ⟨Test.snd_le, Test.fst_le.trans Test.fst_le⟩).trans Test.fst_le)
  have d := R.absorb k x z f n
  rw [← hp,← hs] at d
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at n

  have e : rootsTest s 0 =
      tap D.y.sym + tap x.root.sym + tap z.root.sym + tap f.root.sym := by
    rw [hs, rootsTest_insert, rootsTest_insert, rootsTest_insert, rootsTest_singleton]
    · abel
    all_goals simp; tauto
  have a : A ≤ rootsTest s 0 := by
    rw [e]
    exact add_le_add (add_le_add (add_le_add le_rfl (x.from_root _)) (z.from_root _)) (f.from_root _)
  have b : rootsTest s 0 ≤ A := by
    rw [e]
    exact add_le_add (add_le_add (add_le_add le_rfl (x.to_root _)) (z.to_root _)) (f.to_root _)
  have g := good_roots s 0
  exact ⟨l.up a,((g.transfer (.le a) (.le b)).H_frame g (l.up a) (.le b)).trans d⟩

lemma Safe.absorb_fresh (R : D.Ready) (g : S.Safe) (h : Supply S.τ.roots a)
    (mu : u.ticket ∈ a) (mv : v.ticket ∈ a) (ne : u.ticket ≠ v.ticket) :
    (S.plus a).Absorbs u v := by
  have nat : t.Native := not_not.mp (h.fresh _ mu).free
  obtain ⟨k,rfl⟩ := nat
  obtain ⟨x,rfl⟩ := (h.fresh _ mu).origin (s₀ := .key k)
  obtain ⟨z,rfl⟩ := (h.fresh _ mv).origin (s₀ := .key k)
  intro f old
  have m := old
  have mx : x.root ∈ Expedition.sites a := site mu
  have mz : z.root ∈ Expedition.sites a := site mv
  rw [τ_plus, mem_roots_enlarge, not_or] at m

  have yy := g.y
  have nx := Finset.disjoint_right.mp h.dis mx
  have nz := Finset.disjoint_right.mp h.dis mz
  have sep : x.root ≠ z.root := fun e => ne (h.inj mu mv e)
  have n : [D.y,x.root,z.root,f.root].Nodup := by simp; grind
  obtain ⟨l,d⟩ := absorb_at R k x z f n
  have sub : ({D.y,x.root,z.root,f.root} : Finset E.Root) ⊆ ((S.plus a).Fueled f).roots := by
    simp [Finset.insert_subset_iff,Fueled,τ_plus,yy,mx,mz]
  have t := g.plus R h
  exact ((t.burn old).H_origin
    (t.burn_ticket R (Finset.mem_union_right _ mu) (Finset.mem_union_right _ mv))
    sub l).trans d

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
