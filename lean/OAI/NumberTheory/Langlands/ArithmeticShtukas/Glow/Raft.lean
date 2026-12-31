module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Inlet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arc
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Candidate

/-!
# A singleton cube in the spare roles

Slice the rail. Reset the grades outside the good years so their
widths are as prescribed *in every year* (copy the grades literally
from one good year). Then take the convoy at base one. The vertices
are singleton packets and even their full year tags are literally
realized by the words of those packets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications PIT Supply Cube Filter
open scoped Ac

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
    {e : Edict M D ι} {n : ℕ}

def plot (e : Edict M D ι) : Hedge M :=
  ⟨e.st,e.roles,e.region,e.guard⟩

def launch (g : Vtx n → Grain M.N) (a : D)
    (f : ∀ {s t : Vtx n}, s ≤ t → MX M (g s).box (g t).box) :
    Board M D n :=
  ⟨fun s => (g s).sheet (level s • a), f⟩

structure Raft (e : Edict M D ι) (n) (w : Col → ℚ) (a : D) where
  g : Vtx n → Grain M.N
  mx : ∀ {s t : Vtx n}, s ≤ t → MX M (g s).box (g t).box
  runs : e.program.Runs (launch g a mx)
  tile : e.program.Tile (launch g a mx)
  width s : (g s).width = level s • w

  year s i : (g s).year i = level s • w
  grown s : (plot e).Grown (g s)
  rank s : rank M e.st.U (g s).box = 1

private def Takes (e : Edict M D ι) (x : Vtx n → Sheet M.N D) :=
  ∃ f, e.program.Runs ⟨x, f⟩ ∧ e.program.Tile ⟨x, f⟩

/- Motions with literal widths. -/

private def boated (m : Motion M n) (w : Col → ℚ) (s : Vtx n) : Grain M.N :=
  ⟨fun i => undeg ((m i).gain s),
    level s • w, fun i => tUnit _ ⊗ₒ (m i).ped⟩

private def start (m : Motion M n) (w : Col → ℚ) (a : D) : Convoy M D n :=
  ⟨1,⟨w,fun _ => w,a⟩,fun i _ => m i⟩

private theorem boat_eq (m : Motion M n) (w : Col → ℚ) (a : D)
    (v : ∀ i, (m i).HasWidth w) (s) :
    (start m w a).board.obj s = (boated m w s).sheet (level s • a) := by
  apply Sheet.ext
  · funext i
    exact congrArg (fun x => Pkt.atom x (tUnit _ ⊗ₒ (m i).ped)) ((zero_add _).trans (v i s).1.symm)
  · change 0 + (level s • (Entry.mk w (fun _ => w) a)) = _
    rw [zero_add]
    exact Entry.ext rfl (funext fun i => (v i s).2.symm) rfl

private def carries {i : I} (r : (M.bench i).S.Region) (h : Hop M i n) :=
  ∀ j {s t} (l : s ≤ t), (M.bench i).s.Supports r (h.walk j l).arr

variable {w : Col → ℚ} {a : D}

private theorem voyage
    (g : e.guard = .any _)
    (m : Motion M n)
    (r : ∀ i, (m i).HasWidth w)
    (u : ∀ᶠ i in e.st.U.f, (m i).Sound ∧ carries (e.region i) (m i))
    (p : ∀ m' : Motion M n, (∀ᶠ i in e.st.U.f, m' i = m i) →
      e.motion ⟨w,fun _ => w,a⟩ m')
    (width : ∀ k : ℕ, e.st.F.supports (k • w))
    (usage : ∀ s, Usage e.st.U e.st.K e.st.F e.roles (boated m w s).w) :
    Nonempty (Raft e n w a) := by
  have rank₁ (s) : ∀ᶠ i in e.st.U.f, (M.bench i).rank ((boated m w s).aux i) = 1 := by
    filter_upwards [u] with i v
    change (M.bench i).rank (tUnit _ ⊗ₒ (m i).ped) = _
    rw [Bench.rank_tensor,Bench.rank_unit,v.1.rank,one_mul]
  have grow (s) : (plot e).Grown (boated m w s) := {
    usage := usage s
    width := (Approaches.const (width (level s))).congr
      (.of_forall fun i => (r i s).2.symm)
    bound := ⟨1,(rank₁ s).mono fun _ h => h.le⟩
  }
  have c : e.loom.Candidate (start m w a) := {
    ok s := by
      rw [boat_eq m w a r]
      exact ⟨(grow s).parcel _, trivial⟩
    motion q h := p q (h.mono fun _ ⟨_,l⟩ => l.symm)
    sound := u.mono fun i h _ => ⟨h.1, r i⟩
    legal {s t} l := by
      constructor
      · filter_upwards [u] with i v j
        rintro ⟨⟩ ⟨⟩
        dsimp only [MX.val, Convoy.board]
        erw [Mat.rows_same]
        unfold Ent.wl
        apply Shuttle.supports_regrade
        exact ((v.2 j l).wl _).seq ((M.bench i).s.supports_passive ..)
      · have : e.loom.guard = .any _ := g
        rw [this]
        exact .of_forall fun _ _ _ _ => trivial
  }
  have t : Takes e (fun s => (boated m w s).sheet (level s • a)) := by
    rw [← funext (boat_eq m w a r)]
    exact ⟨_,c.runs,c.tile⟩
  obtain ⟨f,v,d⟩ := t
  refine ⟨⟨_,f,v,d,fun _ => rfl,fun s i => (r i s).2,grow,fun s => ?_⟩⟩
  exact Tendsto.limUnder_eq (tendsto_const_nhds.congr'
    ((rank₁ s).mono fun i h => ((Grain.weight_box _ i).trans h).symm))

private theorem influence {i : I} {J : Type} [DecidableEq J]
    (b : Rack M i J) (r : (M.bench i).S.Region)
    (u : ∀ j w, (M.bench i).s.Supports r (b.grab j w).arr)
    (p : Vtx n → Finset J) :
    carries r (b.hop p) := by
  intro j s t _
  change (M.bench i).s.Supports r (b.walk j (p s) (p t)).arr
  unfold Rack.walk Rack.take
  split
  · exact Shuttle.supports_regrade _ _ (u _ _)
  · exact Stored.supports_zero ..

/-- Slice at 1, assuming constant fee-year widths. -/
theorem raft_of_rail
    (g : e.guard = .any _)
    (width : ∀ k : ℕ, e.st.F.supports (k • w))
    {b : Rail M n} {θ : ℚ → Entry I D}
    (l : b.Licit e.loom θ e.region)
    (p : θ 1 = ⟨w,fun _ => w,a⟩) :
    Nonempty (Raft e n w a) := by
  let c := b.slice 1 (fun _ => 0)
  have fit : ∀ᶠ i in e.st.U.f, Arc.Fits (b.k i) 1 (0 : Fin n → ℕ) :=
    (l.grows.eventually (eventually_ge_atTop 1)).mono fun _ => Arc.fits_one
  have sound : ∀ᶠ i in e.st.U.f,
      (c i).Sound ∧ carries (e.region i) (c i) := by
    filter_upwards [l.sound, l.support] with i h u
    exact ⟨{
      rank := h.rank
      bot := by
        change deg ((sectionAt _ _ _ ⊥).biUnion _) = _
        rw [Arc.bot, Finset.biUnion_empty, deg_empty]
      id := fun _ _ => h.id _ _
      seq := fun j _ _ _ u v => h.seq j (Arc.mono _ _ _ u) (Arc.mono _ _ _ v)
    }, influence _ _ u _⟩
  have exactYear : ∀ᶠ i in e.st.U.f, (c i).HasWidth w := by
    filter_upwards [fit,l.width,l.sound] with i f h q s
    rw [p] at h
    have eq := f.width_section q.disj h s
    rw [one_smul] at eq
    rw [show (c i).gain s = deg _ from rfl, undeg_deg]
    exact ⟨rfl,eq⟩
  classical
  obtain ⟨j,hj⟩ := exactYear.exists
  let m : Motion M n := fun i =>
    if (c i).HasWidth w then c i else ⟨tUnit _,(c j).gain,fun _ _ _ _ => 0⟩
  have same : ∀ᶠ i in e.st.U.f, m i = c i :=
    exactYear.mono fun _ h => ite_eq_left h
  refine voyage g m ?_ ?_ ?_ width ?_
  · intro i
    unfold m
    split
    · assumption
    · exact hj
  · filter_upwards [sound,same] with i h k
    rwa [k]
  · intro m' h
    rw [← p]
    exact l.motion 1 one_pos (fun _ => 0) (fit.mono fun _ => Arc.Fits.fits) _
      ((h.and same).mono fun _ v => v.1.trans v.2)
  · intro s
    refine l.usage.mono (same.mono fun i h => ?_)
    change undeg ((m i).gain s) ⊆ _
    rw [h, show (c i).gain s = deg _ from rfl, undeg_deg]
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
