module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reed
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Ink
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reflected

/-!
# Solos pay far stability

Given single-tag column, row and duo fees, in any scenes, a system
of spanning complex readings implies all far tests. This is a
local-to-all-weaves reduction.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Probability.Langlands.Cov _root_.Filter Grant
open scoped Topology _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

open port brush

variable {g : Ground} {D : Hub} {r : ℝ} {Ω : Type} {p : Run Ω}
    {κ : Type} {E : κ → Type} [∀ a, Fintype (E a)] [∀ a, Nonempty (E a)]
    {I C m n : Type} [Fintype I] [Fintype C] [Fintype m] [Fintype n]
    [DecidableEq I] [DecidableEq C]

/-- Genuinely matrix fees use beaded arrows at a single level per block. -/
def Beaded (D : Hub) (p : Run Ω) (u v : ℕ)
    (B : ∀ i, Matrix n m (D.W (p.k i))) (A : Ω → Matrix n m ℂ) :=
  ∀ᶠ i in p.f, ∀ j k, Bead D (p.k i) u v (B i j k) (A i j k)

omit [Fintype n] in
lemma Beaded.chord {u v} {B} {A : Ω → Matrix n m ℂ} (c : Beaded D p u v B A)
    {l d} (h : ∀ i, l i = u) (e : ∀ i, d i = v) :
    Chord D p l d A (fun i => flow (B i)) := by
  apply bead_chord
  simp only [h,e]
  exact c.mono fun _ x i j => x j i

namespace Score

variable (s : Score g D E)

def PairSolo (a y : κ) (A : ℕ → Matrix (E y) (E a) ℂ) :=
  ∃ (Ω : Type) (p : Run Ω) (d w : Fogs g p)
    (Y B : ∀ i, Matrix (E y) (E a) (D.W (p.k i))),
    Scene d w ∧ Beaded D p (s.inner a) (s.inner y) B (fun i => A (p.k i)) ∧
    (tiny p).Pays fun i =>
      (d i).feed (s.note a _) (s.note y _) (duo (flow (Y i)) (flow (B i)))

def ColSolo (a : κ) (A : ℕ → Matrix (E a) Unit ℂ) :=
  ∃ h : Horn, 0 < h.rank ∧ s.outer false < h.level ∧
  ∃ (Ω : Type) (p : Run Ω) (d w : Fogs g p)
    (Y B : ∀ i, Matrix (E a) Unit (D.W (p.k i))),
    Scene d w ∧ Beaded D p (s.outer false) (s.inner a) B (fun i => A (p.k i)) ∧
    (tiny p).Pays fun i =>
      (d i).feed (blast g D h _) (s.note a _) (bus (flow (Y i)) (flow (B i)))

def RowSolo (a : κ) (A : ℕ → Matrix Unit (E a) ℂ) :=
  ∃ h : Horn, h.rank < 0 ∧ h.level < s.outer true ∧
  ∃ (Ω : Type) (p : Run Ω) (d w : Fogs g p)
    (Y B : ∀ i, Matrix Unit (E a) (D.W (p.k i))),
    Scene d w ∧ Beaded D p (s.inner a) (s.outer true) B (fun i => A (p.k i)) ∧
    (tiny p).Pays fun i =>
      (d i).feed (s.note a _) (blast g D h _) (fax (flow (Y i)) (flow (B i)))

private lemma tone {Q : ℕ → Point C} (q : Hue Q) :
    Tame (p.scale 0.813) fun i => Q (p.k i) :=
  (show Tame (p.scale 0.81) _ from ⟨q.1.back p,q.2.back p⟩).weaken (by norm_num)

variable {s} {L : Layout E I C}
namespace Tuned
variable (H : s.Tuned r)
include H

lemma cert {w : Fogs g p} (hw : Focus w) {u : m ↪ C} {v : n ↪ C} (a : Apart u v)
    {A : ℕ → Matrix n m ℂ} (b : Budget reach A)
    {f} (c : Chord D p (s.pitch L ∘ u) (s.pitch L ∘ v) (fun i => A (p.k i)) f)
    {gates}
    (pay : Spun s.cloth L w (tiny p) gates (fun i => stitch a (f i))) (z : Bool) :
    Cert reach finish (s.cloth.measure z L) u v A :=
  ⟨a,H.law.keeps H.tune.costs hw pay (b.safe_port a)
    (fun _ q => sharp_tiny (H.tune.reed a (s.pitch L) c (q.timbre p))) z⟩

variable {a y : κ}

lemma pair {u : E a ↪ C} {v : E y ↪ C}
    (l : L.Has a u) (k : L.Has y v) (ne : a ≠ y)
    {A} (h : s.PairSolo a y A) (b : Budget reach A) (z : Bool) :
    Cert reach finish (s.cloth.measure z L) u v A := by
  obtain ⟨_,_,_,_,Y,B,i,c,pay⟩ := h
  have e := l.apart k ne
  exact H.cert i.toFocus e b (c.chord (L.levels_has _ _ l) (L.levels_has _ _ k))
    (H.law.internal i (fun _ h => h) e l k
      (fun j => flow (Y j)) (fun j => flow (B j)) pay) z

variable {x : C} {u : E a ↪ C}

lemma column (l : L.Has a u) (k : L.Free x) (t : L.late x = false)
    {A} (h : s.ColSolo a A) (b : Budget reach A) (z : Bool) :
    Cert reach finish (s.cloth.measure z L) (one x) u A := by
  obtain ⟨h,q,r,_,p,d,_,Y,B,i,c,pay⟩ := h
  have f : s.pitch L x = s.outer false := by rw [pitch, L.levels_free _ _ x k, t]
  have e := k.apart l
  exact H.cert i.toFocus e b (c.chord (fun _ => f) (L.levels_has _ _ l))
    (H.law.column i (fun _ h => h) e (fun _ _ => k _) l
      (fun j => flow (Y j)) (fun j => flow (B j)) (fun j => blast g D h (p.k j))
      (fun m => sharp_tiny (H.tune.hears d (tone m) (s.pitch L) h
        (one x) q (show s.pitch L x < _ by rwa [f]))) pay) z

lemma row (l : L.Has a u) (k : L.Free x) (t : L.late x = true)
    {A} (h : s.RowSolo a A) (b : Budget reach A) (z : Bool) :
    Cert reach finish (s.cloth.measure z L) u (one x) A := by
  obtain ⟨h,q,r,_,p,d,_,Y,B,i,c,pay⟩ := h
  have f : s.pitch L x = s.outer true := by rw [pitch, L.levels_free _ _ x k, t]
  have e := (k.apart l).symm
  exact H.cert i.toFocus e b (c.chord (L.levels_has _ _ l) (fun _ => f))
    (H.law.row i (fun _ h => h) e (fun _ _ => k _) l
      (fun j => flow (Y j)) (fun j => flow (B j)) (fun j => blast g D h (p.k j))
      (fun m => sharp_tiny (H.tune.sounds d (tone m) (s.pitch L) h
        (one x) q (show _ < s.pitch L x by rwa [f]))) pay) z

end Tuned

omit [Fintype n] in
def liner (D : Hub) (k : ℕ) (A : Matrix n m ℂ) (x : Ribbon (D.W k) m) :
    Ribbon (D.W k) n :=
  fun j => ∑ i, (sax D k).lin (A j i) (x i)

lemma lined (D : Hub) {A : ℕ → Matrix n m ℂ} (b : Budget reach A)
    (u : m → ℕ) (v : n → ℕ) :
    Chord D home u v A (fun k => liner D k (A k)) := by
  have e (j i) : Budget (home.scale 0.86) (fun k => A k j i) :=
    (b.entry ..).mono (home.scales (by norm_num))
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun i => (e j i).width] with k h
  exact ⟨fun j i => (sax D k).lin (A k j i),fun j i => .lin (h j i),fun _ _ => rfl⟩

lemma Tuned.external (H : s.Tuned r) {x y : C} (hx : L.Free x) (hy : L.Free y)
    (h : x ≠ y) {A : ℕ → Matrix Unit Unit ℂ} (b : Budget reach A) (z : Bool) :
    Cert reach finish (s.cloth.measure z L) (one x) (one y) A :=
  let d := (apart_one_one x y).mpr h
  H.cert (p := home) (L := L) (A := A) (f := fun k => liner D k (A k))
    clear_scene.toFocus d b (lined D b _ _)
    (H.law.shell (p := home) (L := L) (b := tiny home) clear_scene (fun _ h => h)
      (fun _ _ => hx _) (fun _ _ => hy _) d
      (fun k => liner D k (A k))) z

section Play
variable {R J : Type} {N : R → ℕ} [∀ a, NeZero (N a)]
    {c : Score g D (Tag.shape (J := J) N)}

/-- Solo basis assignment. -/
structure Ensemble (c : Score g D (Tag.shape (J := J) N)) : Prop where
  column (a) (k : Tag.isC a) :
    ∃ X : ℕ → Frame (Tag.shape N a), Safe reach X ∧ ∀ j,
      c.ColSolo a (fun k => Matrix.of fun i _ => (X k).val i j)
  row (a) (k : (Tag.showM a).isC) :
    ∃ X : ℕ → Frame (Marker.shape N a), Safe reach X ∧ ∀ i,
      c.RowSolo (.showM a) (fun k => Matrix.of fun _ j => (X k).val i j)
  input (r j l) :
    ∃ X : ℕ → Frame (Sq (N r)), Safe reach X ∧
      c.PairSolo (.aid r j l) (.showM ⟨.d r j,l⟩) (fun k => (X k).val)
  output (r j l) :
    ∃ X : ℕ → Frame (Sq (N r)), Safe reach X ∧
      c.PairSolo (.showM ⟨.d r j,l⟩) (.showM ⟨.t r,1⟩) (fun k => (X k).val)

lemma Tuned.far (H : c.Tuned r) (e : c.Ensemble) : c.cloth.FarTests := by
  intro z I C _ _ _ _ L
  constructor
  · exact fun h g ne _ b => H.external h g ne b z
  · intro x k b t p a l
    obtain ⟨X,s,v⟩ := e.column _ a
    refine ⟨X,s,fun j => H.column l k b (v j) ?_ z⟩
    exact budget_matrix.mpr fun i _ => s.1.entry i j
  · intro x k b t p a l
    obtain ⟨X,s,v⟩ := e.row _ a
    refine ⟨X,s,fun i => H.row l k b (v i) ?_ z⟩
    exact budget_matrix.mpr fun _ j => s.1.entry i j
  · intro r j l p q hp hq
    obtain ⟨X,s,v⟩ := e.input r j l
    exact ⟨X,s,H.pair hp hq (by simp) v s.1 z⟩
  · intro r j l p q hp hq
    obtain ⟨X,s,v⟩ := e.output r j l
    exact ⟨X,s,H.pair hp hq (by simp) v s.1 z⟩

end Play

end Score

end OAI.NumberTheory.Langlands.BlochKato.Cal
