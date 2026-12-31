module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Purse

/-!
# Starting stages from individual inputs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Desk

variable {lens : Unit} [Observer lens]

open Thin Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal NumberField Multiset
open Real (log)
open scoped Topology

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {T : Teller V} {m : ℕ} {L M : Type}
  [Finite L] [Nonempty L] [Finite M] [Nonempty M]

variable {x : Load T} {p : Past x m} {R : Root p L} {A : Stack V L}
abbrev Load.one (T : Teller V) (u : Bundle V) (h : Generated T.P u.file) : Load T where
  I := Unit
  u _ := u
  legal _ := h

namespace Root

variable {u : Bundle V} {h : Generated T.P u.file} (p : Past (Load.one T u h) m)

def one {d} (hd : TailClock m d) : Root p u.file.L where
  proj := (Equiv.funUnique Unit u.file.L).symm
  pos _ := d
  late _ := hd

variable {d : Clock} (hd : TailClock m d)

lemma one_code : (one p hd).code = u.port.code := by
  rw [code,iSup_unique]
  rfl

lemma one_scene :
    (one p hd).scene = (mix (u.page ∘ p.wire ())).vert d.read := by
  funext σ
  rw [scene,iSup_unique]
  exact pad_pull_id _

lemma made_zero {A : Stack V u.file.L} {c r}
    (e : plate A = mix (u.page ∘ p.wire ()))
    (b : Badge A r u.file.cap (c + (u.file.phi - T.h u))) :
    Made (one p TailClock.zero) A c := by
  refine ⟨_,_,r,u.file.cap,Ink.bot,?_,?_,?_⟩
  · rw [sup_bot_eq,one_scene,e]
    funext σ
    simp [Raster.vert]
  · rw [Load.cap,add_zero,Fintype.sum_unique]
  · rw [Load.discount,Fintype.sum_unique]
    exact b

lemma admit_packet {o e} (r : u.Ready T.rigid o e) {c} (k : T.h u < c) :
    ∃ A : Stack V u.file.L, Made (one p TailClock.zero) A c ∧
      focus A 0 = mix (u.page ∘ p.wire ()) ∧ Ready A {⟨⟨0,o⟩,u.port.code,e⟩} := by
  obtain ⟨A,w,⟨_,b⟩,r,_⟩ := T.admit u h _ _ r _ (p.real ()) (p.finite ())
    (c + (u.file.phi - T.h u)) (by linarith)
  exact ⟨A,made_zero p w b,(by funext σ; simp [focus,Raster.vert] : focus A 0 = plate A).trans w,r⟩

lemma hatch {t : Lot} {y : u.file.L → t.X}
    (k : ∀ ρ, u.file.A.Realizes ρ → t.Marks (u.page ρ) y) :
    t.Marks (mix (u.page ∘ p.wire ())) y :=
  T.deliver.hatch t (by rw [Set.range_comp]; exact (p.finite ()).image _)
    (fun g => k _ (p.real () g))

end Root

/-- Schedule the inputs to cover all order/tie possibilities:
take any one representative for each possibility. -/
lemma Past.schedule (x : Load T) :
    ∃ m, ∃ (p : Past x m), p.Complete := by
  let cmp (r : {r // x.frame.Realizes r}) (i j) : Prop := r.1 i < r.1 j
  let D := Set.range cmp
  have : Nonempty D :=
    ⟨_,⟨⟨_,x.frame.realizes_pick⟩,rfl⟩⟩
  choose rep e using fun d : D => d.property
  obtain ⟨f,surj⟩ := exists_surjective_nat D
  obtain ⟨n,b⟩ := Finite.exists_le (fun z : D × x.frame.C => (rep z.1).1 z.2)
  refine ⟨n+1,⟨fun i g c => (rep (f g)).1 ⟨i,c⟩,
    fun _ _ _ _ k => (rep _).2 _ _ (.earlier _ k),
    fun i g c => Nat.lt_succ_of_le (b (f g,⟨i,c⟩))⟩,?_⟩
  intro r k
  obtain ⟨g,h⟩ := surj ⟨_,⟨⟨r,k⟩,rfl⟩⟩
  have u : cmp (rep (f g)) = cmp ⟨r,k⟩ := by rw [e,h]
  exact ⟨g,fun i j => (congrFun (congrFun u i) j).to_iff⟩

abbrev Load.nil (T : Teller V) : Load T :=
  ⟨Empty,Empty.elim,by intro i; exact Empty.elim i⟩

def Root.nil (p : Past (Load.nil T) m) : Root p Unit where
  proj := ⟨fun _ i => Empty.elim i,fun _ => (),fun _ => rfl,fun _ => funext fun i => Empty.elim i⟩
  pos := Empty.elim
  late i := Empty.elim i

lemma Made.nil (p : Past (Load.nil T) m) : Made (Root.nil p) (⊥ : Stack V Unit) 0 := by
  obtain ⟨d,H,k⟩ := Budget.unit (V := V)
  refine ⟨_,_,d,H,Ink.bot,?_,?_,?_⟩
  · rw [sup_bot_eq]; funext σ
    rw [Root.scene,iSup_of_empty]; rfl
  · obtain ⟨_,h⟩ := k.cap.exists
    simp only [Pi.bot_apply,bill,Pad.loss_unit] at h
    simpa [Load.cap] using h.le_of_const
  · simpa [Load.discount]

lemma Purse.nil (T : Teller V) (o : Pole) :
    Purse T (⊥ : Stack V Unit) {⟨⟨0,o⟩,⊥,0⟩} 0 := by
  obtain ⟨_,p,h⟩ := Past.schedule (Load.nil T)
  exact direct ⟨Made.nil p,h⟩ (sound_unit.live.ready.add_bot _)
    (Usable.empty.cons ⟨TailClock.zero,bot_le⟩)

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
