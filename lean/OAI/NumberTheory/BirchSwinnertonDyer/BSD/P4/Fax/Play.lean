module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Concert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Faithful

/-!
# Passive enlargement and shrinking of support for plays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 Log


section
variable {R : Realization} {X Y Z : Raw R.A}
  {x : Signal R X Y} {q : Nat.Primes} {S T : Set ℝ}

lemma raw_cancel {r : ℕ} (hr : r ≠ 0) {f g : X ⟶ Y} (e : r • f = r • g) :
    f = g := by
  have := Raw.faithful_baseChange _ R.W.toΛ_injective
  apply (full R).map_injective
  apply smul_right_injective _ (show (r : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr hr)
  dsimp only
  rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,← Functor.map_nsmul,e,Functor.map_nsmul]

/-- Received, even after division by r, with given support. -/
def Received (r : ℕ) (S : Set ℝ) (x : Signal R X Y) :=
  ∃ f, (∀ p n, (red R p n).map (r • f) = x p n) ∧ f.over (R.live S)

variable {r : ℕ}

lemma Received.mono (h : Received r S x) (le : S ⊆ T) : Received r T x :=
  let ⟨f,e,o⟩ := h
  ⟨f,e,fun i j => R.live.mono le (o i j)⟩

lemma Received.inter (h : Received r S x) (k : Received r T x) : Received r (S ∩ T) x := by
  obtain ⟨f,e,o⟩ := h
  obtain ⟨g,d,z⟩ := k
  by_cases hr : r = 0
  · subst r
    exact ⟨0,fun p n => by rw [← e]; simp,fun _ _ => Subring.zero_mem _⟩
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain rfl : f = g := raw_cancel hr (Proj.Hom.ext_matrix (Matrix.ext fun i j =>
    R.reduce_jointly p fun n => congrArg (fun a => a.matrix i j) ((e p n).trans (d p n).symm)))

  exact ⟨f,e,by rw [R.live_inter]; exact fun i j => ⟨o i j,z i j⟩⟩

abbrev Primed (S : Set ℝ) (q : Nat.Primes) (x : Signal R X Y) :=
  Seed (physical S) q x

lemma Primed.mono (h : Primed S q x) (le : S ⊆ T) : Primed T q x :=
  let ⟨g,e,o⟩ := h
  ⟨g,e,fun i j => R.paletteΛ.mono (physical_mono le) (o i j)⟩

abbrev pre (f : Z ⟶ X) (x : Signal R X Y) : Signal R Z Y :=
  fun p n => (red R p n).map f ≫ x p n

open P3.Viewport in
lemma Primed.pre (h : Primed S q x) (f : Z ⟶ X) (o : f.over (R.live S)) :
    Primed S q (pre f x) := by
  obtain ⟨g,e,v⟩ := h
  refine ⟨(full R).map f ≫ g, ?_, .comp ((over_full f (physical S)).mpr o) v⟩
  rw [SeedEquation,audition_comp,audition_full,Functor.map_comp,e,
    ← standard.transmit_compress q,← standard.transmit_comp]

end

section

variable {R : Realization} [R.World] {α I : Type} {b : Budget α} {B : α → AxBlock ℝ I}
  {U V : Seen R b B} {u : Boxed U} {v : Boxed V} {i : α}

lemma Addr.diff (l r : Addr u) (s : Addr v) (x : U ⟶ V) :
    l.signal s i x = pre ((l.rep.send r.rep (𝟙 _)).raw i) (r.signal s i x) := by
  have h := ap_send l r (𝟙 _)
  rw [u.ap_id] at h
  funext p n
  let t : Sonde R b B := .mk i p n
  have k := (l.pt t).send_comp (r.pt t) (s.pt t) (𝟙 _) (x t)
  rw [Category.id_comp,show (l.pt t).send _ (𝟙 _) = _ from h t] at k
  exact (congrArg ((RawOver.forget _).map) k).trans (Functor.map_comp ..)

end


variable {C : Context} {W V U : WX C}
    [Subsingleton W.α] [Subsingleton V.α] [Subsingleton U.α]

abbrev board (t : W.T) := (wire W).rig t 1

open SharedCat
namespace Msg
variable (m : Msg) (i : W.I) (l : Cut ℝ) (t : W.T) (c : ℝ) (d : ℕ)

abbrev port := (m.line i l).rig t (m.word i c)

structure Ready : Prop where
  board : Nonempty (Addr (board t))
  port : Nonempty (Addr (m.port i l t c))

def Hum (q : Nat.Primes) :=
  ∃ (r : Addr (board t)) (a : Addr (m.port i l t c)),
    ∀ j, Primed (W.B j).s q (r.signal a j (m.fax i l t c d))

lemma thin_iff {n} (r : Addr (board t)) (a : Addr (m.port i l t c)) :
    m.Thin i l t c d n ↔ ∀ j, Received n (W.B j).s (r.signal a j (m.fax i l t c d)) :=
  ⟨fun h => (r.lite_signal_iff a n _).mp h.lite,
   fun h => ⟨(r.lite_signal_iff a n _).mpr h⟩⟩

variable {m i l t c d} {q : Nat.Primes}
lemma Hum.ready (h : m.Hum i l t c d q) : m.Ready i l t c :=
  let ⟨r,a,_⟩ := h
  ⟨⟨r⟩,⟨a⟩⟩


variable (s : W.Step V) (k : m.Loaded l c d)

lemma Ready.up (h : m.Ready i l t c) : m.Ready (s.e i) l (s.tm t) c :=
  let ⟨⟨r⟩,⟨a⟩⟩ := h
  ⟨⟨r.relay s (wire_step s)⟩,⟨a.relay s (m.address_step s i l c)⟩⟩

include k

lemma Hum.up (h : m.Hum i l t c d q) : m.Hum (s.e i) l (s.tm t) c d q := by
  obtain ⟨r,a,h⟩ := h
  refine ⟨r.relay s (wire_step s),a.relay s (m.address_step s i l c),fun j => ?_⟩
  erw [← signal_step s i k]
  exact (h (s.r j)).mono (s.sub j).subset

variable {n : ℕ}

lemma Thin.up (h : m.Thin i l t c d n) (f : m.Ready i l t c) :
    m.Thin (s.e i) l (s.tm t) c d n := by
  obtain ⟨⟨r⟩,⟨a⟩⟩ := f
  rw [thin_iff (r := r.relay s (wire_step s)) (a := a.relay s (m.address_step s i l c))]
  intro j
  erw [← signal_step s i k]
  exact ((m.thin_iff i l t c d r a).mp h _).mono (s.sub j).subset


lemma receive_down (h : m.Thin (s.e i) l (s.tm t) c d n)
    (r : Addr (board t)) (a : Addr (m.port i l t c))
    (j : V.α) (o : W.α) :
    Received n (V.B j).s (r.signal a o (m.fax i l t c d)) := by
  rw [Subsingleton.elim o (s.r j),signal_step s i k]
  exact (thin_iff ..).mp h j

lemma thin_down (s' : W.Step U) (h : m.Thin (s.e i) l (s.tm t) c d n)
    (h' : m.Thin (s'.e i) l (s'.tm t) c d n)
    (meet : ∀ o, ∃ j j', (V.B j).s ∩ (U.B j').s ⊆ (W.B o).s)
    (f : m.Ready i l t c) :
    m.Thin i l t c d n := by
  obtain ⟨⟨r⟩,⟨a⟩⟩ := f
  refine (m.thin_iff i l t c d r a).mpr fun o => ?_
  obtain ⟨j,j',le⟩ := meet o
  exact ((receive_down s k h r a j o).inter (receive_down s' k h' r a j' o)).mono le

omit k

lemma Hum.monitor (h : m.Hum i l t 0 d q) (r : Addr (board t)) (j : W.α)
    (k : m.Loaded l 0 d) (p : Spare i t) : Monitor m l r j i d q := by
  obtain ⟨b,a,h⟩ := h
  refine ⟨p,a,coherent_fax i t k r a j,?_⟩
  rw [r.diff b]
  exact (h j).pre _ (VP.Hom.over _ _)


lemma concert (o : W.α) (n : Network m l C.R.b) (p : n.Armed d)
    {j : W.I} (ne : i ≠ j) (sp : Spare i t) (sq : Spare j t)
    (h : m.Hum i l t 0 d q) (g : m.Hum j l t 0 d q) :
    m.Play i l t 0 d :=
  let ⟨r⟩ := h.ready.board
  n.play p ne (h.monitor r o (p none).out sp) (g.monitor r o (p none).out sq)

end Msg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
