module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Laws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PhaseScalar

/-!
# Two scalar laws, implementation
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Vol.PMBase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped Cut



open Log
variable {P : Probe.{0}} [P.Saturated] {W : Ban ℝ P} {I : Type} {A : PMBase W I}
  {X : A.arch.exact.Cat} {x : End X}

lemma Exponential.project {p} (h : A.Exponential x p) :
    A.project.map p = 𝟙 _ := by
  obtain ⟨a,h, r, m,rfl⟩ := h
  have h₀ : a 0 = 𝟙 _ := by simpa using h 0
  rw [project_mat]
  change _ = (Proj.Rep.id _).arrow
  congr 1
  apply Proj.Rep.ext
  change projectMF r.mat = staticMF (W := W) (Proj.Hom.mat (𝟙 X))
  rw [m]
  change staticMF (W := W) (Proj.Hom.mat (a 0)) = _
  rw [h₀]

lemma exponential_time {t} (ht : A.Allows t) (hx : ∀ i, (A.arch.eval i).map x = t • 𝟙 _) :
    A.Exponential x (A.time _ ht) := by
  apply Exponential.of_tracks
  refine ⟨A.timeRep _ ht, ?_, rfl⟩
  rw [timeRep_mat]
  ext i y j
  apply Formal.ext
  intro n
  rw [translate_apply,repack_apply]
  change (Formal.const (Proj.Hom.mat (𝟙 X) i y j) ≫ Formal.time W t) n = _
  rw [Formal.const_comp_apply, Formal.time_apply,Linear.comp_smul,Category.comp_id,
    A.arch.eval_entry, A.arch.eval_entry]
  have l := A.look_expansion x i
  rw [hx] at l
  have e : (A.arch.eval i).map (A.expansion x n) =
      Formal.time ((A.arch.eval i).obj X) t n :=
    congrArg (· n) (l.trans (Formal.Exp_smul_one _))
  rw [e,Formal.time_apply,(A.arch.eval i).map_id,Linear.smul_comp,Linear.comp_smul]

lemma Console.Sounds.head {L T D : Type}
    [Finite L] [LinearOrder L] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D] [IsDirectedOrder D]
    {ρ : RayData L D T} {c : A.Console ρ}
    {y p} (h : c.Sounds true y p) :
    (Sh.push (Obj.change A.project)).map p = 𝟙 _ := by
  have k := (c.pm'.change A.project).toIsSheaf
  apply k.ext_high k
  rw [Γmap_id]
  refine c.high.mono ?_
  rintro d ⟨_,⟨r⟩⟩
  let g := Txn.push (Obj.change A.project) c.Y
  let t := c.atPM r
  let s := t.viaTxn g
  change (Γmap _).app ((TMap.id T) d) = 𝟙 _
  apply (s.send_inj s).mp
  have e := g.viaTxn_send g t t (Txn.natRel_push (Obj.change A.project) p d)
  rw [RepBy.send_id]
  exact e.trans (Exponential.project (h r))

end BSD.P3.Vol.PMBase

namespace BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}
variable {e : Crossing (hs.wx u)} {f : (hs.wx u).Depth} {F : Flavor I}
  {w : (hs.wx u).α → Wrd (hs.wx u).I} {ps : List (Cut (hs.wx u).T)}
variable {o b b' : I → ℝ} {j : I → ℕ}

def tone (c : Deck P hs) (t : ℝ) : c.X ⟶ c.X :=
  tint (W := hs.wx u) c.X (fun _ => t)

lemma tone_sounds {c : Deck P hs} (a : Tuned c e F)
    {t} (ht : (P.pm C s).Allows t) :
    c.Sounds true (tone c t) ((P.pm C s).timeSh _ ht) := by
  intro d R r
  rw [PMBase.Console.hear,PMBase.Pulse,
    ((c.atPM r).send_eq _ _ _).mpr ((P.pm C s).timeSh_rel ht (c.atPM r))]
  exact PMBase.exponential_time ht fun i =>
    a.calibration.view.lit.see_tint (a := fun _ => t) (.const ..) r i

lemma Tuned.translate {c : Deck P hs} (a : Tuned c e (.exp b)) (a' : Tuned c e (.exp b'))
    {t} (ht : (P.pm C s).Allows t) (hb : ∀ i, b i + t = b' i) :
    a.phase ≫ (P.pm C s).timeSh _ ht = a'.phase := by
  apply (a.sounds.comp (tone_sounds a ht) (a.calibration.comm (tone c t))).unique
  have eq : a.wave + tone c t = a'.wave :=
    a.calibration.plus a'.calibration t hb
  rw [eq]
  exact a'.sounds

lemma Tuned.double {c : Deck P hs} (a : Tuned c e (.saw o j)) (a' : Tuned c e (.saw o (j+1)))
    (β : Bool) (hβ : ∀ i t, t ∈ (e.p i).times → (ClockFace.unit (o i)).digit (j i) t = β)
    (ht : (P.pm C s).Allows β.toNat) :
    a.phase ≫ a.phase = a'.phase ≫ (P.pm C s).timeSh _ ht := by
  apply (a.sounds.comp a.sounds rfl).unique
  have eq : a.wave + a.wave = a'.wave + tone c β.toNat :=
    a.calibration.double a'.calibration β hβ
  rw [eq]
  exact a'.sounds.comp (tone_sounds a' ht) (a'.calibration.comm _)

section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {A : Type*} [Category* A] {X Y : T ⥤ A} {k : T}

lemma Reads.append {hk : 0 ≤ k} {a : Sat X X k} {m : X ⟶ Y} {p : Y ⟶ Y}
    (w : Reads hk a m p) {x y} (sq : x ≫ m = m ≫ y) :
    Reads hk (a.append x) m (p ≫ y) := by
  rw [Reads,append_twice,sq, ← append_twice,w,book_append,Category.assoc]

lemma descend_append [Abelian A] {ps qs} (r : QSlot.Restr X ps qs)
    (a : Sat (QSlot X ps) (QSlot X ps) k) {p q}
    (sq : p ≫ QSlot.res _ _ _ r = QSlot.res _ _ _ r ≫ q) :
    (a.descend r r).append q = (a.append p).descend r r := by
  symm
  rw [Sat.descend_eq_iff]
  intro x y h
  have e := congrArg (fun g => NatTrans.app g y) sq
  simp only [NatTrans.comp_app] at e
  rw [Sat.append_app, ← Category.assoc,a.res_descend,Category.assoc, ← e,
    ← Category.assoc,Sat.append_app]

/-- Descent retains a projected identity. -/
private lemma map_zero_descend [Abelian A] {B : Type*} [Category* B] (G : A ⥤ B)
    [G.PreservesEpimorphisms] {ps qs} (r : QSlot.Restr X ps qs)
    (a : Sat (QSlot X ps) (QSlot X ps) k)
    (hk : 0 ≤ k) (h : a.map G = (Sat.id _).relax hk) :
    (a.descend r r).map G = (Sat.id _).relax hk := by
  refine Sat.ext fun x y hy => ?_
  let g := homOfLE ((le_add_of_nonneg_right hk).trans hy)
  have e : G.map (a.app x y hy) = G.map ((QSlot X ps).map g) :=
    congrArg (fun f => Sat.app f x y hy) h
  let m := QSlot.res _ _ _ r
  change G.map _ = G.map ((QSlot X qs).map g)
  rw [← cancel_epi (G.map (m.app x)),← G.map_comp,a.res_descend,G.map_comp,e,
    ← G.map_comp,m.naturality,G.map_comp]

lemma Reads.map {B : Type*} [Category* B] (G : A ⥤ B)
    {hk : 0 ≤ k} {a : Sat X X k} {m : X ⟶ Y} {p : Y ⟶ Y}
    (w : Reads hk a m p) :
    Reads hk (a.map G) (Functor.whiskerRight m G) (Functor.whiskerRight p G) := by
  refine Sat.ext fun x y h => ?_
  rw [Sat.append_app,book_app,NatTrans.comp_app]
  change G.map (a.app _ _ _) ≫ G.map (m.app y) =
    G.map _ ≫ G.map _ ≫ G.map _
  rw [← G.map_comp,← Sat.append_app,w,book_app,NatTrans.comp_app,G.map_comp,G.map_comp]
end

namespace Proof

lemma exp_time (h : Ready P e f (.exp b)) (h' : Ready P e f (.exp b'))
    {t} (ht : (P.pm C s).Allows t) (hb : ∀ i, b i + t = b' i)
    (hw : (hs.wx u).Valid w) (k : Forced e w ps) :
    (h.on hw k).append ((P.pm C s).timeSh _ ht) = h'.on hw k := by
  have edge : (h.edge hw).append ((P.pm C s).timeSh _ ht) = h'.edge hw := by
    exact edge_ext hw fun a =>
      ((h.mark_reads hw a).append ((P.pm C s).timeSh_natural ht _)).same (h'.mark_reads hw a)
        ((h.station hw a).tuned.translate (h'.station hw a).tuned ht hb)
  rw [Ready.on,descend_append _ _ ((P.pm C s).timeSh_natural ht _),edge,Ready.on]

lemma saw_double (h : Ready P e f (.saw o j)) (h' : Ready P e f (.saw o (j + 1)))
    (β : Bool) (hβ : ∀ i t, t ∈ (e.p i).times → (ClockFace.unit (o i)).digit (j i) t = β)
    (hw : (hs.wx u).Valid w) (k : Forced e w ps)
    (ht : (P.pm C s).Allows β.toNat) :
    (h.on hw k).comp (h.on hw k) =
    ((h'.on hw k).append ((P.pm C s).timeSh _ ht)).relax
      (le_add_of_nonneg_right h.charge_nonneg) := by
  let le := le_add_of_nonneg_right (a := charge e f) h.charge_nonneg
  have edge : (h.edge hw).comp (h.edge hw) =
      ((h'.edge hw).append ((P.pm C s).timeSh _ ht)).relax le := by
    exact edge_ext hw fun a =>
      ((h.mark_reads hw a).comp (h.mark_reads hw a)).same
        (((h'.mark_reads hw a).append ((P.pm C s).timeSh_natural ht _)).relax le)
        ((h.station hw a).tuned.double (h'.station hw a).tuned β hβ ht)
  rw [Ready.on,Ready.on, ← Sat.descend_comp,edge,Sat.descend_relax,
    descend_append _ _ ((P.pm C s).timeSh_natural ht _)]

lemma saw_head (h : Ready P e f (.saw o j))
    (hw : (hs.wx u).Valid w) (k : Forced e w ps) :
    (h.on hw k).push (Obj.change (P.pm C s).project) = (Sat.id _).relax h.charge_nonneg := by
  let J := (P.pm C s).project
  let F := Obj.change J
  let G := (Functor.whiskeringRight (Chart (hs.wx u).I) _ _).obj F
  have edge : (h.edge hw).push F = (Sat.id _).relax h.charge_nonneg := by
    have z := (((free_edge e).pm hw (P.paint hs)).change J).toIsSheaf
    refine ((cover P e hw).push F).sat_ext z z (fun a => ?_)
    have w : Reads h.charge_nonneg ((h.edge hw).push F)
        ((Sh.push F).map (mark (P.paint hs) e _ a))
        ((Sh.push F).map (h.station hw a).phase) :=
      (h.mark_reads hw a).map G
    exact w.same (reads_id _ _) (h.station hw a).tuned.sounds.head
  exact map_zero_descend G ((P.paint hs).restrict k) (h.edge hw) h.charge_nonneg edge

end Proof
end BSD.P6.Phase

end OAI.NumberTheory.BirchSwinnertonDyer
