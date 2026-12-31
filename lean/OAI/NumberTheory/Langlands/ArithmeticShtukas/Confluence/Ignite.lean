module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.SparkPair

/-! Obtain paired sparks from a marked occurrence. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
open scoped Ac
open Filter Topology Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} {t d : ℝ} {j : s.Day t} {R : S.Region} {X Y : K}


variable [Serre.Available.{0}] [Brew] {r : s.Repeat}

theorem Replays.crk {f : s.Ray X Y} {g : s.I → s.Ray X Y} (h : Replays r f g) (t : ℝ) :
    Tendsto (fun i => s.D.W.crk t (g i)) s.U.f (𝓝 (s.D.W.crk t f)) := by
  unfold Wires.crk
  rw [← r.ex.mat_rk f, h]
  exact s.U.tendsto_crk_bmat (fun _ => s.D) (s.spread (s.root X))
    (s.spread (s.root Y)) g t

theorem Replays.flaw_lim {f : s.Ray X Y} {g : s.I → s.Ray X Y} (h : Replays r f g)
    (marked : Marked s.D.W t (t - d) f) (hd : 0 ≤ d) :
    Tendsto (fun i => flaw s.D.W t (t - d) (g i)) s.U.f (𝓝 0) := by
  rw [← marked.zero]
  simp only [flaw_eq (sub_le_self t hd)]
  exact (tendsto_const_nhds.add ((h.crk _).const_mul 2)).sub (h.crk _)

theorem Replays.seq {Z : K} {f : s.Ray X Y} {g : s.I → s.Ray X Y} (h : Replays r f g)
    {f' : s.Ray Y Z} {g' : s.I → s.Ray Y Z} (h' : Replays r f' g') :
    Replays r (f ≫ₐ f') (fun i => g i ≫ₐ g' i) := by
  rw [Replays, r.ex.mat_seq, h, h', ← s.U.bmat_seq]

/-- Replay the entire marked occurrence, up to an isomorphism on its
source. The only approximate conclusion concerns the mark itself. -/
theorem ignite (laws : j.Laws d) (hd : 0 ≤ d) (ex : j.Extracts r) (bank : S.Bank R)
    {n : s.Ray X X} (marked : Marked s.D.W t (t - d) n)
    (hn : Held s R n) {f : s.Ray X Y} (hf : Held s R f) :
    ∃ (c : s.I → Crack j d R X Y) (q : s.Ray X X), q.IsIso ∧ Held s R q ∧
      Replays r (q ≫ₐ n ≫ₐ f) (fun i => (c i).m.f ≫ₐ (c i).p.f) ∧
      Tendsto (fun i => (c i).flaw) s.U.f (𝓝 0) := by
  obtain ⟨a, p, ha, u, u'⟩ := belay laws ex bank hf
  obtain ⟨q, m, hq, v, v'⟩ := belay laws ex bank
    (hn.seq (u.inv (e := ha.iso)))
  obtain ⟨b, w, t⟩ := laws.split_inc
  refine ⟨fun i => ⟨m i, p i, n, marked, hn, b, w, t⟩, q, hq, v, ?_,
    v'.flaw_lim ((marked.post ha.iso.inv_isIso).pre hq) hd⟩
  convert v'.seq u' using 1
  erw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc ha.iso.inv, ha.iso.inv_hom]
  simp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence
