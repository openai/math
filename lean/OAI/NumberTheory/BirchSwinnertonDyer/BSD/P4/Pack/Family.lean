module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Patch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Build
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP

/-!
# Packing in families

Over plot index `I`, a sequence of local projectives becomes `x : VP ...`
at indices `I × ℕ`, budget pulled back from I. A packed projective is
`X : VP ...` over I equipped with pointwise patches `p`. `Fits x X p`:
compatible with VP, in particular the encoding/decoding are jointly tame.

When supports, plot etc are `Ready`, one can pack any local morphism
to a morphism of VP on I. No global chart choices are needed in the
statement.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
open Log CategoryTheory

variable {I : Type} {R : Type*} [Ring R]

/-- Budget equivalent to a basic one. -/
def Ordinary (b : Budget I) : Prop :=
  ∃ u : I → ℝ, b.Le (.basic u) ∧ (Budget.basic u).Le b

lemma Ordinary.basic (u : I → ℝ) : Ordinary (.basic u) :=
  ⟨u, .rfl, .rfl⟩

/-- Ready to pack on a support pair at ordinary budgets. -/
structure Ready (L : Plot R) (W : I → Window R) (s : I × ℕ → Subring R)
    (t : I → Subring R) : Prop where
  le : s ≤ fun j => t j.1
  builds : Builds L (rows W)
  cut_mem (i c n) : ((W i).cut c).e n ∈ t i
  d_comm (i n) : ∀ x ∈ s (i,n), Commute ((W i).d n) x
  closed (i c) : ((W i).cut c).Closed (t i)

/-- Permissible presentation on the packed side. -/
def Window.Allows (W : Window R) {X : Raw R} (s : X.shape → Tint)
    (a : Presentation X) (v : a.n → Tint) : Prop :=
  ∀ k, Slide (W.e v k) a.i.matrix (W.e s k) ∧ Slide (W.e s k) a.p.matrix (W.e v k)

variable {L : Plot R} {W : I → Window R} {b : Budget I}
  {s : I × ℕ → Subring R} {t : I → Subring R}

abbrev Patches (W : I → Window R) (x : VP L (b.comp Prod.fst) s) (X : VP L b t) :=
  ∀ i, Patch (W i) (fun k => x.raw (i,k)) (X.raw i)

/-- Compatibility with licenses, supports. -/
structure Fits (x : VP L (b.comp Prod.fst) s) (X : VP L b t) (p : Patches W x X) : Prop where
  le : s ≤ fun j => t j.1
  over (i) : (p i).over (t i)
  enc : VP.Good ((VP.enlarge le).obj x) ((VP.reindex Prod.fst).obj X)
    (fun j => (p j.1).enc j.2)
  dec : VP.Good ((VP.reindex Prod.fst).obj X) ((VP.enlarge le).obj x)
    (fun j => (p j.1).dec j.2)
  chart : ∃ a, X.Licensed a ∧ ∀ i, ∃ v, (W i).Allows (p i).tint (a i) v

namespace Fits

variable {x y : VP L (b.comp Prod.fst) s} {X Y : VP L b t}
variable {p : Patches W x X} {q : Patches W y Y}

/-- Encoding as an actual VP morphism. -/
def encode (h : Fits x X p) :
    (VP.enlarge h.le).obj x ⟶ (VP.reindex Prod.fst).obj X :=
  ⟨_, fun j => (h.over _).1 j.2, h.enc⟩

def decode (h : Fits x X p) :
    (VP.reindex Prod.fst).obj X ⟶ (VP.enlarge h.le).obj x :=
  ⟨_, fun j => (h.over _).2 j.2, h.dec⟩

/-- Reindexing, changing budget and enlarging supports. -/
lemma pull (h : Fits x X p) {J : Type} (r : J → I)
    {c : Budget J} (hc : (b.comp r).Le c)
    {s' : J × ℕ → Subring R} {t' : J → Subring R}
    (hs : ∀ j, s (r j.1, j.2) ≤ s' j) (ht : ∀ j, t (r j) ≤ t' j)
    (hle : s' ≤ fun j => t' j.1) :
    Fits ((VP.pull (fun j => (r j.1,j.2)) (hc.comp Prod.fst) hs).obj x)
      ((VP.pull r hc ht).obj X)
      (W := fun j => W (r j)) (fun j => p (r j)) where
  le := hle
  over j :=
    ⟨fun k => Proj.Hom.overMono (ht j) ((h.over _).1 k),
      fun k => Proj.Hom.overMono (ht j) ((h.over _).2 k)⟩
  enc := h.enc.pull (fun j : J × ℕ => (r j.1, j.2)) (hc.comp Prod.fst) (fun j => ht j.1)
  dec := h.dec.pull (fun j : J × ℕ => (r j.1, j.2)) (hc.comp Prod.fst) (fun j => ht j.1)
  chart := by
    obtain ⟨a,ha,aw⟩ := h.chart
    exact ⟨fun j => a (r j), X.license_pull ha r hc, fun j => aw (r j)⟩

end Fits

private lemma in_chart {w : Window R} {x y : ℕ → Raw R} {X Y : Raw R}
    {p : Patch w x X} {q : Patch w y Y} {f : ∀ k, x k ⟶ y k}
    (hf : ∀ k, Slide (w.loc k) (f k).matrix (w.loc k))
    {a : Presentation X} {c : Presentation Y}
    {u : a.n → Tint} {v : c.n → Tint}
    (ha : w.Allows p.tint a u) (hc : w.Allows q.tint c v)
    {M : Matrix c.n a.n R}
    (h : w.Mat v u (fun k => a.encode c (p.send q f k)) M)
    (sep : w.Separates) :
    p.Has q f (p.pack q f) ∧ M = a.encode c (p.pack q f) := by
  have hai : w.Mat u p.tint (fun _ => a.i.matrix) a.i.matrix := .const fun k => (ha k).1
  have hap : w.Mat p.tint u (fun _ => a.p.matrix) a.p.matrix := .const fun k => (ha k).2
  have hci : w.Mat v q.tint (fun _ => c.i.matrix) c.i.matrix := .const fun k => (hc k).1
  have hcp : w.Mat q.tint v (fun _ => c.p.matrix) c.p.matrix := .const fun k => (hc k).2
  obtain ⟨F, hF, -⟩ := Patch.exists_of_mat (p:=p) (q:=q) sep hf _
    (((hcp.mul h).mul hai).congr fun k => by
      rw [Presentation.encode, ← Proj.Hom.matrix_comp, ← Proj.Hom.matrix_comp]
      congr 1
      simp)
  refine ⟨hF.to_pack, h.eq_of_same sep ?_⟩
  exact (hci.mul hF.to_pack.mat).mul hap

lemma Builds.ordinary (b : Budget I) (hb : Ordinary b)
    (h : Builds L (rows W))
    {m n : I → Shape} (x : ∀ i, ℕ → Matrix (m i) (n i) R)
    (ht : L.Good (b.comp Prod.fst)
      (m := fun j : I × ℕ => m j.1) (n := fun j => n j.1)
      (fun j => x j.1 j.2))
    (u : ∀ i, m i → Tint) (v : ∀ i, n i → Tint)
    (hc : ∀ i k, Slide ((W i).e (u i) k) (x i k) ((W i).e (v i) k)) :
    L.Good b (m := m) (n := n)
      (fun i => (W i).packMat (u i) (x i)) ∧
      ∀ i, (W i).Mat (u i) (v i) (x i) ((W i).packMat (u i) (x i)) := by
  obtain ⟨z,hbu,hub⟩ := hb
  obtain ⟨hX,hM⟩ := h.assemble_mat z x (ht.mono (hbu.comp Prod.fst)) u v hc
  exact ⟨hX.mono hub,hM⟩

namespace Ready
variable {x y z : VP L (b.comp Prod.fst) s} {X Y Z : VP L b t}
variable {p : Patches W x X} {q : Patches W y Y} {r : Patches W z Z}

theorem assembly (h : Ready L W s t) (hb : Ordinary b)
    (hp : Fits x X p) (hq : Fits y Y q) (f : x ⟶ y) :
    let f' i k := f.raw (i,k)
    let F i := (p i).pack (q i) (f' i)
    (∀ i, (p i).Has (q i) (f' i) (F i)) ∧
    (∀ i, (F i).over (t i)) ∧ VP.Good X Y F := by
  intro f' F
  have hf i k : Slide ((W i).loc k) (f' i k).matrix ((W i).loc k) :=
    fun _ _ => h.d_comm _ _ _ (f.over ..)
  obtain ⟨a,ha,haW⟩ := hp.chart
  obtain ⟨c,hc,hcW⟩ := hq.chart
  choose u haW using haW
  choose v hcW using hcW
  let M i k := (a i).encode (c i) ((p i).send (q i) (f' i) k)
  let g := hp.decode ≫ (VP.enlarge h.le).map f ≫ hq.encode
  obtain ⟨hg,hm⟩ := h.builds.ordinary b hb M
    (g.good (X.license_pull ha Prod.fst .rfl) (Y.license_pull hc Prod.fst .rfl))
    v u (fun i k => ((hcW i k).1.mul ((p i).send_slide _ k (hf i k))).mul (haW i k).2)
  have hf' i := in_chart (hf i) (haW i) (hcW i) (hm i) (h.builds.separates i)
  refine ⟨fun i => (hf' i).1, fun i => ?_, VP.Good.test ha hc (hg.congr fun i => (hf' i).2)⟩
  exact (hf' i).1.over (h.closed i) (h.cut_mem i) (hp.over i) (hq.over i)
    fun k => Proj.Hom.overMono (h.le _) (f.over _)

/-- Pack on VP arrows. -/
def map (h : Ready L W s t) (hb : Ordinary b)
    (hp : Fits x X p) (hq : Fits y Y q) (f : x ⟶ y) :
    X ⟶ Y :=
  ⟨_, (h.assembly hb hp hq f).2.1, (h.assembly hb hp hq f).2.2⟩

lemma raw_map (h : Ready L W s t) (hb : Ordinary b)
    (hp : Fits x X p) (hq : Fits y Y q) (f : x ⟶ y) (i) :
    (h.map hb hp hq f).raw i = (p i).pack (q i) (fun k => f.raw (i,k)) := rfl

lemma has_map (h : Ready L W s t) (hb : Ordinary b)
    (hp : Fits x X p) (hq : Fits y Y q) (f : x ⟶ y) (i) :
    (p i).Has (q i) (fun k => f.raw (i,k)) ((h.map hb hp hq f).raw i) :=
  (h.assembly hb hp hq f).1 i

variable (h : Ready L W s t) (hb : Ordinary b)
  (hp : Fits x X p) (hq : Fits y Y q) (hr : Fits z Z r)

lemma map_eq (f : x ⟶ y) (F : X ⟶ Y)
    (hF : ∀ i, (p i).Has (q i) (fun k => f.raw (i,k)) (F.raw i)) :
    h.map hb hp hq f = F :=
  VP.Hom.ext fun i => (hF i).eq (h.builds.separates i)

lemma map_id : h.map hb hp hp (𝟙 _) = 𝟙 _ :=
  h.map_eq hb _ _ _ _ fun _ => Patch.Has.id _

lemma map_comp (f : x ⟶ y) (g : y ⟶ z) :
    h.map hb hp hr (f ≫ g) = h.map hb hp hq f ≫ h.map hb hq hr g :=
  h.map_eq hb _ _ _ _ fun _ => (h.has_map hb _ _ _ _).comp (h.has_map hb _ _ _ _)

lemma map_zero : h.map hb hp hq 0 = 0 :=
  h.map_eq hb _ _ _ _ fun _ => Patch.Has.zero

lemma map_add (f g : x ⟶ y) :
    h.map hb hp hq (f + g) = h.map hb hp hq f + h.map hb hp hq g :=
  h.map_eq hb _ _ _ _ fun _ => (h.has_map hb _ _ _ _).add (h.has_map hb _ _ _ _)

def mapIso (f : x ≅ y) : X ≅ Y where
  hom := h.map hb hp hq f.hom
  inv := h.map hb hq hp f.inv
  hom_inv_id := by rw [← map_comp, f.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, f.inv_hom_id, map_id]

variable {C : Type*} [Category* C]

/-- Pack a diagram with chosen packed objects. -/
@[instance_reducible]
def functor (d : C ⥤ VP L (b.comp Prod.fst) s) (D : C → VP L b t)
    {p : ∀ c, Patches W (d.obj c) (D c)}
    (hp : ∀ c, Fits (d.obj c) (D c) (p c)) :
    C ⥤ VP L b t where
  obj := D
  map f := h.map hb (hp _) (hp _) (d.map f)
  map_id c := by rw [d.map_id, map_id]
  map_comp _ _ := by rw [d.map_comp, ← map_comp]

instance [Preadditive C] (d : C ⥤ VP L (b.comp Prod.fst) s) [d.Additive]
    (D : C → VP L b t)
    {p : ∀ c, Patches W (d.obj c) (D c)}
    (hp : ∀ c, Fits (d.obj c) (D c) (p c)) :
    (h.functor hb d D hp).Additive where
  map_add := by intros; dsimp [functor]; rw [d.map_add, map_add]

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
